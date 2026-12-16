//! Independent tiny-TCB certificate verifier for failure-preserving loop-record
//! SROA (`loop_record_sroa`, `docs/TODO.md §6.1`).
//!
//! Verifies every scalarized `DirectRecordMake`, `GammaRecordSplit`, and
//! `ThetaRecordState` site in strictly iterative `O(V + E + |C|)` time using
//! only Layer 0/1 dependencies (`zed-ds`, `zed-hash`, `zed-intern`, `zed-zir`):
//! domain-separated BLAKE3 digest, `@cryptosafe` isolation, bijective slot-to-field
//! mapping, non-escaping record verification, field symbol/index/type match,
//! `RecordGet` forwarding equivalence, and failure-atom preservation.

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_zir::{NodeId, RegionId, ValueId, ZirError, ZirModule, alpha_hash_module, validate_module};

use crate::Grade;
use crate::sroa_check_replay::{UseIndex, compute_cryptosafe_region_mask, verify_sroa_site};

/// Domain-separation tag for BLAKE3 [`SroaCert`] commitments.
pub const SROA_CERT_HASH_TAG: &str = "zed.verify.sroa_cert.v1";

/// Kind of record-scalarizing site witnessed by [`SroaSiteCert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SroaSiteKind {
    /// Direct `RecordMake` whose `RecordGet` consumers are forwarded to field values.
    DirectRecordMake,
    /// `Gamma` whose branch results are `RecordMake`s, split into multi-output `Gamma`.
    GammaRecordSplit,
    /// `Theta` loop carrying a non-escaping record scalarized into per-field slots.
    ThetaRecordState,
}

/// Bijective mapping between one original record field and its scalarized SSA slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SroaSlotMap {
    /// Interned record field name (`#field`).
    pub field_sym: SymId,
    /// Zero-based canonical field index in the record layout.
    pub field_index: u32,
    /// Original field value in `before`.
    pub orig_value: ValueId,
    /// Scalarized replacement value in `after`.
    pub scalar_value: ValueId,
}

/// Witness for a single `RecordGet(field_sym)` consumer folded to a scalarized slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SroaFoldedGet {
    /// Original `RecordGet(field_sym)` node in `before`.
    pub get_node: NodeId,
    /// Replacement scalar value in `after`.
    pub folded_value: ValueId,
    /// Index into `SroaSiteCert::slots`.
    pub slot_index: u32,
}

/// Per-site witness proving a single record scalarization preserves semantics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SroaSiteCert {
    /// Structural kind of scalarization site.
    pub kind: SroaSiteKind,
    /// Enclosing region of `source_node`.
    pub region: RegionId,
    /// Original `RecordMake`, `Gamma`, or `Theta` node in `before`.
    pub source_node: NodeId,
    /// Original record SSA value in `before`.
    pub record_value: ValueId,
    /// Bijective per-field scalarization slot map.
    pub slots: Vec<SroaSlotMap>,
    /// All `RecordGet` consumers folded away by this scalarization.
    pub folded_gets: Vec<SroaFoldedGet>,
    /// Failure atoms that must remain preserved on scalarized edges.
    pub preserved_failure_atoms: Vec<SymId>,
}

/// Complete domain-separated certificate covering one loop-record SROA pass.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SroaCert {
    /// Canonical alpha-invariant BLAKE3 hash of the pre-SROA `ZirModule`.
    pub before_hash: Digest,
    /// Canonical alpha-invariant BLAKE3 hash of the post-SROA `ZirModule`.
    pub after_hash: Digest,
    /// Ordered per-site SROA witnesses.
    pub sites: Vec<SroaSiteCert>,
    /// Domain-separated BLAKE3 commitment over all fields above.
    pub cert_digest: Digest,
}

/// Audit report returned upon successful independent verification of [`SroaCert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SroaAuditReport {
    /// Verification grade (`Grade::Proved`).
    pub grade: Grade,
    /// Number of scalarized record sites verified.
    pub sites_verified: usize,
    /// Total scalarized field slots verified.
    pub slots_verified: usize,
    /// Total folded `RecordGet` projections verified.
    pub gets_verified: usize,
    /// Verified pre-SROA module digest.
    pub before_hash: Digest,
    /// Verified post-SROA module digest.
    pub after_hash: Digest,
    /// Verified certificate commitment digest.
    pub cert_digest: Digest,
}

/// Fail-closed error variants produced by [`verify_sroa_cert`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum SroaCheckError {
    /// The pre-SROA module failed structural ZIR validation.
    #[error("invalid before ZIR module: {0}")]
    InvalidBeforeModule(ZirError),
    /// The post-SROA module failed structural ZIR validation.
    #[error("invalid after ZIR module: {0}")]
    InvalidAfterModule(ZirError),
    /// Certificate commitment digest does not match canonical recomputation.
    #[error("SROA certificate digest mismatch")]
    CertDigestMismatch,
    /// Pre-SROA module alpha-hash does not match `cert.before_hash`.
    #[error("SROA certificate before-module hash mismatch")]
    BeforeHashMismatch,
    /// Post-SROA module alpha-hash does not match `cert.after_hash`.
    #[error("SROA certificate after-module hash mismatch")]
    AfterHashMismatch,
    /// Same `source_node` appears more than once in `cert.sites`.
    #[error("duplicate SROA source site {source_node}")]
    DuplicateSourceSite {
        /// Duplicated source node handle.
        source_node: NodeId,
    },
    /// Out-of-bounds region, node, or value handle in a site witness.
    #[error("out-of-bounds handle in SROA site {site_index}")]
    InvalidSiteId {
        /// Zero-based index into `cert.sites`.
        site_index: usize,
    },
    /// Attempted to scalarize a record inside a `@cryptosafe` region.
    #[error("@cryptosafe region violation at {region}")]
    CryptosafeRegionViolation {
        /// Forbidden `@cryptosafe` region.
        region: RegionId,
    },
    /// Site carries zero scalarized slots.
    #[error("empty slot mapping at SROA source {source_node}")]
    EmptySlotMapping {
        /// Source node with empty slots.
        source_node: NodeId,
    },
    /// Slot mapping fails bijectivity (duplicate field index, symbol, or scalar value).
    #[error("non-bijective slot mapping at SROA source {source_node}")]
    NonBijectiveSlotMapping {
        /// Source node with non-bijective slots.
        source_node: NodeId,
    },
    /// `source_node` kind or output does not match `site.kind` and `record_value`.
    #[error("SROA source kind mismatch at {source_node}")]
    SourceKindMismatch {
        /// Mismatched source node.
        source_node: NodeId,
    },
    /// Original record value escapes beyond recorded non-escaping consumers.
    #[error("escaping record value {record_value} cannot be scalarized")]
    EscapingRecordValue {
        /// Escaping record SSA handle.
        record_value: ValueId,
    },
    /// Field index, field symbol, or original field value disagrees with `RecordMake`.
    #[error("field index or symbol mismatch at {source_node} slot {slot_index}")]
    FieldIndexOrSymbolMismatch {
        /// Source node being verified.
        source_node: NodeId,
        /// Zero-based mismatched slot index.
        slot_index: usize,
    },
    /// Scalarized slot `EdgeFact` type is incompatible with original field type.
    #[error("field type mismatch at {source_node} slot {slot_index}")]
    FieldTypeMismatch {
        /// Source node being verified.
        source_node: NodeId,
        /// Zero-based mismatched slot index.
        slot_index: usize,
    },
    /// Folded `RecordGet` node does not match the target slot's symbol or scalar value.
    #[error("folded RecordGet mismatch at {get_node}")]
    FoldedGetMismatch {
        /// Mismatched `RecordGet` node.
        get_node: NodeId,
    },
    /// A failure atom required on the scalarized state was dropped.
    #[error("failure atom {atom:?} dropped at SROA source {source_node}")]
    FailureAtomDropped {
        /// Source node being verified.
        source_node: NodeId,
        /// Dropped failure atom symbol.
        atom: SymId,
    },
}

/// Computes the canonical `#cert`-domain BLAKE3 digest of an [`SroaCert`].
#[must_use]
pub fn compute_sroa_cert_digest(
    before_hash: Digest,
    after_hash: Digest,
    sites: &[SroaSiteCert],
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(SROA_CERT_HASH_TAG);
    h.write_bytes(before_hash.as_bytes());
    h.write_bytes(after_hash.as_bytes());
    h.write_u64(sites.len() as u64);
    for s in sites {
        let kind_tag = match s.kind {
            SroaSiteKind::DirectRecordMake => 0,
            SroaSiteKind::GammaRecordSplit => 1,
            SroaSiteKind::ThetaRecordState => 2,
        };
        h.write_tag(kind_tag);
        h.write_u64(u64::from(s.region.0));
        h.write_u64(u64::from(s.source_node.0));
        h.write_u64(u64::from(s.record_value.0));
        h.write_u64(s.slots.len() as u64);
        for slot in &s.slots {
            h.write_u64(u64::from(slot.field_sym.0));
            h.write_u64(u64::from(slot.field_index));
            h.write_u64(u64::from(slot.orig_value.0));
            h.write_u64(u64::from(slot.scalar_value.0));
        }
        h.write_u64(s.folded_gets.len() as u64);
        for fg in &s.folded_gets {
            h.write_u64(u64::from(fg.get_node.0));
            h.write_u64(u64::from(fg.folded_value.0));
            h.write_u64(u64::from(fg.slot_index));
        }
        h.write_u64(s.preserved_failure_atoms.len() as u64);
        for &atom in &s.preserved_failure_atoms {
            h.write_u64(u64::from(atom.0));
        }
    }
    h.finish()
}

/// Builds a domain-separated [`SroaCert`] from `(before, after, sites)`.
pub fn build_sroa_cert(
    before: &ZirModule,
    after: &ZirModule,
    sites: Vec<SroaSiteCert>,
    interner: &Interner,
) -> Result<SroaCert, SroaCheckError> {
    let before_hash =
        alpha_hash_module(before, interner).map_err(SroaCheckError::InvalidBeforeModule)?;
    let after_hash =
        alpha_hash_module(after, interner).map_err(SroaCheckError::InvalidAfterModule)?;
    let cert_digest = compute_sroa_cert_digest(before_hash, after_hash, &sites);
    Ok(SroaCert {
        before_hash,
        after_hash,
        sites,
        cert_digest,
    })
}

/// Independently verifies `cert` against `(before, after)` in strictly
/// iterative `O(V + E + |C|)` time and returns [`Grade::Proved`] on success.
pub fn verify_sroa_cert(
    before: &ZirModule,
    after: &ZirModule,
    cert: &SroaCert,
    interner: &Interner,
) -> Result<SroaAuditReport, SroaCheckError> {
    validate_module(before).map_err(SroaCheckError::InvalidBeforeModule)?;
    validate_module(after).map_err(SroaCheckError::InvalidAfterModule)?;
    let expected = compute_sroa_cert_digest(cert.before_hash, cert.after_hash, &cert.sites);
    if expected != cert.cert_digest {
        return Err(SroaCheckError::CertDigestMismatch);
    }
    let before_hash =
        alpha_hash_module(before, interner).map_err(SroaCheckError::InvalidBeforeModule)?;
    if before_hash != cert.before_hash {
        return Err(SroaCheckError::BeforeHashMismatch);
    }
    let after_hash =
        alpha_hash_module(after, interner).map_err(SroaCheckError::InvalidAfterModule)?;
    if after_hash != cert.after_hash {
        return Err(SroaCheckError::AfterHashMismatch);
    }

    let cs_regions = compute_cryptosafe_region_mask(before);
    let uses = UseIndex::build(before);
    let mut seen_sources = vec![false; before.nodes.len()];
    let mut slots_verified = 0usize;
    let mut gets_verified = 0usize;
    for (idx, site) in cert.sites.iter().enumerate() {
        verify_sroa_site(
            before,
            after,
            site,
            idx,
            &cs_regions,
            &uses,
            &mut seen_sources,
        )?;
        slots_verified += site.slots.len();
        gets_verified += site.folded_gets.len();
    }
    Ok(SroaAuditReport {
        grade: Grade::Proved,
        sites_verified: cert.sites.len(),
        slots_verified,
        gets_verified,
        before_hash,
        after_hash,
        cert_digest: cert.cert_digest,
    })
}
