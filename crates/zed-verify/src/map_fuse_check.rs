//! Independent tiny-TCB certificate verifier for Algebraic Map & Set
//! cross-function fusion (`Phase UMP-4`: Laws M1, M2a, M2b, M2c, M3).
//!
//! Depends only on Layer 0/1 crates (`zed-ds`, `zed-hash`, `zed-intern`, `zed-zir`)
//! and never on `zed-opt` or `zed-stage`.

#![forbid(unsafe_code)]

#[path = "map_fuse_check_replay.rs"]
mod replay;

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::{FuncId, NodeId, PrimOp, ZirError, ZirModule, alpha_hash_module, validate_module};

use crate::Grade;
use replay::{
    check_isolation_boundaries, collect_regions, count_make_ops, verify_make_non_escaping,
    verify_producer_and_injectivity,
};

/// Domain-separation tag for BLAKE3 [`MapFuseCert`] commitments.
pub const MAP_FUSE_CERT_HASH_TAG: &str = "zed.verify.map_fuse_cert.v1";

/// Algebraic Map/Set fusion law witnessed by a [`MapFuseCert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MapFuseLaw {
    /// Law M1: Point-query inversion (`MapGet` / `MapContains`).
    PointQueryInversion,
    /// Law M2a: Injective-key stream/fold/`MapLen` deforestation.
    InjectiveKeyStream,
    /// Law M2b: Duplicate-invariant / idempotent key fold without injectivity.
    IdempotentKeyFold,
    /// Law M2c: Key-preserving Map-to-Map pipeline fusion.
    MapPipeline,
    /// Law M3a: Set membership inversion (`SetContains`).
    SetMembershipInversion,
    /// Law M3b: Injective-element `SetLen` / fold deforestation.
    SetInjectiveStream,
    /// Law M3c: Idempotent Set fold (`any`/`all`/`min`/`max`) without injectivity.
    SetIdempotentFold,
}

impl MapFuseLaw {
    /// Returns the stable wire tag for domain-separated certificate hashing.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::PointQueryInversion => 1,
            Self::InjectiveKeyStream => 2,
            Self::IdempotentKeyFold => 3,
            Self::MapPipeline => 4,
            Self::SetMembershipInversion => 5,
            Self::SetInjectiveStream => 6,
            Self::SetIdempotentFold => 7,
        }
    }

    /// Returns `true` if this law eliminates a `SetMake` rather than a `MapMake`.
    #[must_use]
    pub const fn is_set_law(self) -> bool {
        matches!(
            self,
            Self::SetMembershipInversion | Self::SetInjectiveStream | Self::SetIdempotentFold
        )
    }

    /// Returns `true` if this law requires a verified key/element injectivity proof.
    #[must_use]
    pub const fn requires_injectivity(self) -> bool {
        matches!(
            self,
            Self::InjectiveKeyStream | Self::MapPipeline | Self::SetInjectiveStream
        )
    }

    /// Returns `true` if this law forbids `MapRemove` / `SetRemove` in the producer loop.
    #[must_use]
    pub const fn forbids_remove(self) -> bool {
        matches!(
            self,
            Self::InjectiveKeyStream
                | Self::IdempotentKeyFold
                | Self::MapPipeline
                | Self::SetInjectiveStream
                | Self::SetIdempotentFold
        )
    }
}

/// Structural witness proving every key inserted by a `Theta` builder is unique.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KeyInjectivityCert {
    /// Law does not depend on key uniqueness (M1, M2b, M3a, M3c).
    NotRequired,
    /// Key is directly the induction variable `iv` (or `RangeGet(rng, iv)`) with `stride != 0`.
    DirectInductionVar {
        /// Enclosing producer `Theta` node in `before`.
        theta_node: NodeId,
        /// Zero-based `Theta` parameter slot of the induction variable.
        iv_slot: u32,
        /// Proven non-zero constant step per iteration.
        stride: i64,
    },
    /// Key is `scale * iv + offset` with `scale != 0` and `iv_stride != 0`.
    AffineInductionVar {
        /// Enclosing producer `Theta` node in `before`.
        theta_node: NodeId,
        /// Zero-based `Theta` parameter slot of the induction variable.
        iv_slot: u32,
        /// Proven non-zero constant step of `iv` per iteration.
        iv_stride: i64,
        /// Non-zero multiplicative slope `scale`.
        scale: i64,
        /// Additive constant offset.
        offset: i64,
    },
    /// Key is a tuple whose `tuple_index` component is `scale * iv + offset`.
    TupleComponent {
        /// Enclosing producer `Theta` node in `before`.
        theta_node: NodeId,
        /// Zero-based `Theta` parameter slot of the induction variable.
        iv_slot: u32,
        /// Proven non-zero constant step of `iv` per iteration.
        iv_stride: i64,
        /// Zero-based tuple component carrying the injective affine key.
        tuple_index: u32,
        /// Non-zero multiplicative slope `scale`.
        scale: i64,
        /// Additive constant offset.
        offset: i64,
    },
}

/// Domain-separated certificate witnessing one Algebraic Map/Set fusion step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MapFuseCert {
    /// Function in which the intermediate `Map` or `Set` was eliminated.
    pub func: FuncId,
    /// Algebraic law justifying the transformation.
    pub law: MapFuseLaw,
    /// Eliminated `MapMake` or `SetMake` node in `before`.
    pub eliminated_make_node: NodeId,
    /// Producer `Theta` node building the eliminated collection in `before`.
    pub producer_theta: NodeId,
    /// Key/element injectivity witness (checked independently on `before`).
    pub key_injectivity: KeyInjectivityCert,
    /// Canonical alpha-invariant BLAKE3 hash of the pre-fusion `ZirModule`.
    pub before_hash: Digest,
    /// Canonical alpha-invariant BLAKE3 hash of the post-fusion `ZirModule`.
    pub after_hash: Digest,
    /// Framed `Domain::Zir` BLAKE3 commitment over all fields above.
    pub cert_digest: Digest,
}

/// Audit report returned upon successful verification of a [`MapFuseCert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MapFuseAuditReport {
    /// Verification grade (`Grade::Proved`).
    pub grade: Grade,
    /// Verified algebraic fusion law.
    pub law: MapFuseLaw,
    /// Count of matching `MapMake`/`SetMake` allocations in `func` before fusion.
    pub makes_before: usize,
    /// Count of matching `MapMake`/`SetMake` allocations in `func` after fusion.
    pub makes_after: usize,
    /// Verified pre-fusion module digest.
    pub before_hash: Digest,
    /// Verified post-fusion module digest.
    pub after_hash: Digest,
    /// Verified certificate commitment digest.
    pub cert_digest: Digest,
}

/// Fail-closed error variants produced by [`verify_map_fuse_cert`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum MapFuseCertError {
    /// Pre-fusion module failed structural ZIR validation.
    #[error("invalid before ZIR module: {0}")]
    InvalidBeforeModule(ZirError),
    /// Post-fusion module failed structural ZIR validation.
    #[error("invalid after ZIR module: {0}")]
    InvalidAfterModule(ZirError),
    /// Certificate commitment digest does not match canonical recomputation.
    #[error("map-fuse certificate digest mismatch")]
    CertDigestMismatch,
    /// Pre-fusion module alpha-hash does not match `cert.before_hash`.
    #[error("map-fuse certificate before-module hash mismatch")]
    BeforeHashMismatch,
    /// Post-fusion module alpha-hash does not match `cert.after_hash`.
    #[error("map-fuse certificate after-module hash mismatch")]
    AfterHashMismatch,
    /// Function handle is out of bounds in `before` or `after`.
    #[error("invalid function handle {0}")]
    InvalidFuncId(FuncId),
    /// Fusion crossed a forbidden isolation boundary (`@cryptosafe`, `@memoized`, `ParFork`).
    #[error("forbidden isolation boundary in {func}: {reason}")]
    ForbiddenIsolationBoundary {
        /// Function that violated isolation.
        func: FuncId,
        /// Human-readable boundary reason.
        reason: &'static str,
    },
    /// `eliminated_make_node` is not a valid `MapMake`/`SetMake` in `func`.
    #[error("invalid eliminated make node {0}")]
    InvalidMakeNode(NodeId),
    /// Eliminated collection escapes `func` in `before`.
    #[error("eliminated collection from {make_node} escapes function")]
    EscapingCollection {
        /// Make node whose collection escaped.
        make_node: NodeId,
    },
    /// Key/element injectivity witness is missing, forged, or disproven on `before`.
    #[error("invalid key injectivity witness: {reason}")]
    InvalidKeyInjectivity {
        /// Specific failure reason.
        reason: &'static str,
    },
    /// Post-fusion function did not strictly reduce `MapMake`/`SetMake` allocations.
    #[error("no MapMake/SetMake allocation eliminated ({before} -> {after})")]
    NoAllocationEliminated {
        /// Make count before fusion.
        before: usize,
        /// Make count after fusion.
        after: usize,
    },
}

/// Computes the canonical framed `Domain::Zir` BLAKE3 digest for a [`MapFuseCert`].
#[must_use]
pub fn compute_map_fuse_cert_digest(cert: &MapFuseCert) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(MAP_FUSE_CERT_HASH_TAG);
    h.write_u64(u64::from(cert.func.0));
    h.write_tag(cert.law.tag());
    h.write_u64(u64::from(cert.eliminated_make_node.0));
    h.write_u64(u64::from(cert.producer_theta.0));
    match cert.key_injectivity {
        KeyInjectivityCert::NotRequired => h.write_tag(0),
        KeyInjectivityCert::DirectInductionVar {
            theta_node,
            iv_slot,
            stride,
        } => {
            h.write_tag(1);
            h.write_u64(u64::from(theta_node.0));
            h.write_u64(u64::from(iv_slot));
            h.write_bytes(&stride.to_le_bytes());
        }
        KeyInjectivityCert::AffineInductionVar {
            theta_node,
            iv_slot,
            iv_stride,
            scale,
            offset,
        } => {
            h.write_tag(2);
            h.write_u64(u64::from(theta_node.0));
            h.write_u64(u64::from(iv_slot));
            h.write_bytes(&iv_stride.to_le_bytes());
            h.write_bytes(&scale.to_le_bytes());
            h.write_bytes(&offset.to_le_bytes());
        }
        KeyInjectivityCert::TupleComponent {
            theta_node,
            iv_slot,
            iv_stride,
            tuple_index,
            scale,
            offset,
        } => {
            h.write_tag(3);
            h.write_u64(u64::from(theta_node.0));
            h.write_u64(u64::from(iv_slot));
            h.write_u64(u64::from(tuple_index));
            h.write_bytes(&iv_stride.to_le_bytes());
            h.write_bytes(&scale.to_le_bytes());
            h.write_bytes(&offset.to_le_bytes());
        }
    }
    h.write_bytes(cert.before_hash.as_bytes());
    h.write_bytes(cert.after_hash.as_bytes());
    h.finish()
}

/// Builds a signed [`MapFuseCert`] committing to `before` and `after`.
pub fn build_map_fuse_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    func: FuncId,
    law: MapFuseLaw,
    nodes: (NodeId, NodeId),
    key_injectivity: KeyInjectivityCert,
) -> Result<MapFuseCert, MapFuseCertError> {
    let (eliminated_make_node, producer_theta) = nodes;
    let before_hash =
        alpha_hash_module(before, interner).map_err(MapFuseCertError::InvalidBeforeModule)?;
    let after_hash =
        alpha_hash_module(after, interner).map_err(MapFuseCertError::InvalidAfterModule)?;
    let mut cert = MapFuseCert {
        func,
        law,
        eliminated_make_node,
        producer_theta,
        key_injectivity,
        before_hash,
        after_hash,
        cert_digest: Digest::ZERO,
    };
    cert.cert_digest = compute_map_fuse_cert_digest(&cert);
    Ok(cert)
}

/// Independently verifies a [`MapFuseCert`] against `before` and `after` ZIR modules.
pub fn verify_map_fuse_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    cert: &MapFuseCert,
) -> Result<MapFuseAuditReport, MapFuseCertError> {
    validate_module(before).map_err(MapFuseCertError::InvalidBeforeModule)?;
    validate_module(after).map_err(MapFuseCertError::InvalidAfterModule)?;
    if compute_map_fuse_cert_digest(cert) != cert.cert_digest {
        return Err(MapFuseCertError::CertDigestMismatch);
    }
    let before_hash =
        alpha_hash_module(before, interner).map_err(MapFuseCertError::InvalidBeforeModule)?;
    if before_hash != cert.before_hash {
        return Err(MapFuseCertError::BeforeHashMismatch);
    }
    let after_hash =
        alpha_hash_module(after, interner).map_err(MapFuseCertError::InvalidAfterModule)?;
    if after_hash != cert.after_hash {
        return Err(MapFuseCertError::AfterHashMismatch);
    }
    let b_body = before
        .funcs
        .get(cert.func)
        .ok_or(MapFuseCertError::InvalidFuncId(cert.func))?
        .body;
    let a_body = after
        .funcs
        .get(cert.func)
        .ok_or(MapFuseCertError::InvalidFuncId(cert.func))?
        .body;
    let b_regions = collect_regions(before, b_body);
    check_isolation_boundaries(before, cert.func, &b_regions)?;
    let expected_make = if cert.law.is_set_law() {
        PrimOp::SetMake
    } else {
        PrimOp::MapMake
    };
    verify_make_non_escaping(
        before,
        b_body,
        &b_regions,
        cert.eliminated_make_node,
        expected_make,
    )?;
    verify_producer_and_injectivity(before, &b_regions, cert)?;
    let makes_before = count_make_ops(before, &b_regions, expected_make);
    let makes_after = count_make_ops(after, &collect_regions(after, a_body), expected_make);
    if makes_after >= makes_before {
        return Err(MapFuseCertError::NoAllocationEliminated {
            before: makes_before,
            after: makes_after,
        });
    }
    Ok(MapFuseAuditReport {
        grade: Grade::Proved,
        law: cert.law,
        makes_before,
        makes_after,
        before_hash,
        after_hash,
        cert_digest: cert.cert_digest,
    })
}

#[cfg(test)]
#[path = "map_fuse_check_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "map_fuse_check_cov_tests.rs"]
mod cov_tests;

#[cfg(test)]
#[path = "map_fuse_check_cov_b_tests.rs"]
mod map_fuse_check_cov_b_tests;
