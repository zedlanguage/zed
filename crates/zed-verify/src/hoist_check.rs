//! Independent tiny-TCB certificate verifier for RVSDG loop-invariant and
//! `InitOnce` hoisting (`HoistCert`).
//!
//! Strictly TCB-isolated: depends ONLY on Layer 0/1 primitives (`zed-ds`,
//! `zed-hash`, `zed-intern`, `zed-zir`) and NEVER on `zed-opt` or `zed-stage`.
//! Replays every recorded hoist witness on `before` in strictly iterative
//! `O(V + E)` time, independently re-verifying purity, `@cryptosafe` ceilings,
//! conditional-region barriers, trap safety, and input loop-invariance, then
//! checks that the resulting canonical α-invariant ZIR hash matches `after`.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::{
    NodeId, NodeKind, PrimOp, RegionId, ZirError, ZirModule, ZirType, alpha_hash_module,
    validate_module,
};

use crate::Grade;
use crate::hoist_check_replay::replay_and_verify_steps;

/// Domain-separation version tag for [`HoistCert`] BLAKE3 commitments.
pub const HOIST_CERT_HASH_TAG: &str = "zed.verify.hoist_cert.v1";

/// Hoisting strategy recorded in one [`HoistStepCert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HoistStepKind {
    /// Lift all the way to the function's outermost non-loop scope (`depth == 0`).
    InitOnce,
    /// Lift strictly above inner loops down to `target_depth` (`0` = function body).
    LoopInvariant {
        /// Target loop nesting depth after hoisting (`< from_depth`).
        target_depth: u16,
        /// Whether fallible ops in unproven 0-trip loops remain lazy-guarded.
        lazy_guarded: bool,
    },
}

/// Verifiable step witness recording one completed RVSDG hoist move.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HoistStepCert {
    /// Hoisted ZIR node identifier.
    pub node: NodeId,
    /// Original enclosing `ThetaBody` region.
    pub from_region: RegionId,
    /// Destination dominating ancestor region.
    pub to_region: RegionId,
    /// Original loop nesting depth (`>= 1`).
    pub from_depth: u16,
    /// Destination loop nesting depth (`< from_depth`).
    pub to_depth: u16,
    /// Hoisting kind applied.
    pub kind: HoistStepKind,
    /// Count of invariant `Theta` parameter inputs remapped to outer values.
    pub remapped_inputs: usize,
}

/// Self-contained certificate binding `before_hash -> after_hash` to ordered
/// [`HoistStepCert`] witnesses and trap-safety side-tables.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HoistCert {
    /// Canonical α-invariant BLAKE3 digest of the pre-hoist [`ZirModule`].
    pub before_hash: Digest,
    /// Canonical α-invariant BLAKE3 digest of the post-hoist [`ZirModule`].
    pub after_hash: Digest,
    /// Ordered hoist step witnesses replayed independently by [`verify_hoist_cert`].
    pub steps: Vec<HoistStepCert>,
    /// `Theta` loop nodes statically proved to execute at least once ($T_{\min} \ge 1$).
    pub known_non_zero_trip_loops: Vec<NodeId>,
    /// Fallible nodes whose failure atoms are statically discharged.
    pub discharged_fallible_nodes: Vec<NodeId>,
    /// Framed `Domain::Cert` BLAKE3 commitment over all certificate fields.
    pub cert_digest: Digest,
}

/// Verified audit report returned by [`verify_hoist_cert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct HoistAuditReport {
    /// Proof grade (`Grade::Proved` on successful verification).
    pub grade: Grade,
    /// Number of independently replayed and verified hoist steps.
    pub steps_verified: usize,
    /// Verified α-invariant digest of the pre-hoist module.
    pub before_hash: Digest,
    /// Verified α-invariant digest of the post-hoist module.
    pub after_hash: Digest,
    /// Verified certificate digest.
    pub cert_digest: Digest,
}

/// Fail-closed error taxonomy for independent tiny-TCB [`HoistCert`] verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum HoistCheckError {
    /// Input `before` module failed structural ZIR validation.
    #[error("invalid pre-hoist ZIR module: {0}")]
    InvalidBeforeModule(ZirError),
    /// Output `after` module failed structural ZIR validation.
    #[error("invalid post-hoist ZIR module: {0}")]
    InvalidAfterModule(ZirError),
    /// `cert.before_hash` did not match `alpha_hash_module(before)`.
    #[error("hoist certificate before_hash mismatch")]
    BeforeHashMismatch,
    /// `cert.after_hash` did not match `alpha_hash_module(after)`.
    #[error("hoist certificate after_hash mismatch")]
    AfterHashMismatch,
    /// `cert.cert_digest` did not match the recomputed canonical digest.
    #[error("hoist certificate digest mismatch")]
    CertDigestMismatch,
    /// Same `NodeId` appeared more than once in `cert.steps`.
    #[error("duplicate hoist step for node {0:?}")]
    DuplicateStepNode(NodeId),
    /// Step references a `NodeId` outside `before.nodes`.
    #[error("hoist step node {0:?} out of bounds")]
    NodeOutOfBounds(NodeId),
    /// Step attempts to hoist an unsupported control/structural/call node kind.
    #[error("hoist step node {0:?} has unsupported node kind")]
    UnsupportedNodeKind(NodeId),
    /// Step's `from_region` disagrees with the node's actual region in `before`.
    #[error("hoist step node {node:?} region mismatch: expected {expected:?}, got {actual:?}")]
    RegionMismatch {
        /// Hoisted node ID.
        node: NodeId,
        /// Recorded `from_region`.
        expected: RegionId,
        /// Actual enclosing region in `before`.
        actual: RegionId,
    },
    /// Step's `to_depth` is not strictly shallower than `from_depth` (or `from_depth == 0`).
    #[error("hoist step node {node:?} depth {to_depth} not shallower than {from_depth}")]
    DepthNotShallower {
        /// Hoisted node ID.
        node: NodeId,
        /// Original loop depth.
        from_depth: u16,
        /// Target loop depth.
        to_depth: u16,
    },
    /// Step attempts to hoist an impure or state-touching node.
    #[error("hoist step node {0:?} is impure")]
    ImpureNode(NodeId),
    /// Step attempts to hoist a node inside a `@cryptosafe` function or region.
    #[error("hoist step node {0:?} resides in a @cryptosafe region")]
    CryptosafeNode(NodeId),
    /// Step crosses a conditional (`Gamma`/`ElseHandle`/`ParBool`/`ParFork`) region.
    #[error("hoist step node {0:?} crosses a conditional region")]
    CrossesConditional(NodeId),
    /// Step hoists a fallible node out of an unproven zero-trip `Theta` loop.
    #[error("hoist step node {0:?} is fallible in an unproven zero-trip loop")]
    FallibleInZeroTripLoop(NodeId),
    /// Step depends on a loop-varying value or non-dominating definition.
    #[error("hoist step node {0:?} has a loop-variant dependency")]
    LoopVariantDependency(NodeId),
    /// Step's `to_region` disagrees with the computed dominating target region.
    #[error(
        "hoist step node {node:?} target region mismatch: expected {expected:?}, got {actual:?}"
    )]
    TargetRegionMismatch {
        /// Hoisted node ID.
        node: NodeId,
        /// Recorded `to_region`.
        expected: RegionId,
        /// Independently computed target region.
        actual: RegionId,
    },
    /// Step's `remapped_inputs` count disagrees with independent input remapping.
    #[error("hoist step node {node:?} remapped_inputs mismatch: expected {expected}, got {actual}")]
    RemapCountMismatch {
        /// Hoisted node ID.
        node: NodeId,
        /// Recorded remapped input count.
        expected: usize,
        /// Independently computed remapped input count.
        actual: usize,
    },
    /// Replayed module failed post-replay structural ZIR validation.
    #[error("replayed hoisted ZIR failed validation: {0}")]
    ReplayValidationFailed(ZirError),
    /// Independently replayed module hash disagreed with `cert.after_hash`.
    #[error("independent hoist replay hash disagreed with after module")]
    StructuralReplayMismatch,
}

/// Computes the canonical `Domain::Cert` BLAKE3 digest of a [`HoistCert`].
#[must_use]
pub fn compute_hoist_cert_digest(
    before_hash: Digest,
    after_hash: Digest,
    steps: &[HoistStepCert],
    known_non_zero_trip_loops: &[NodeId],
    discharged_fallible_nodes: &[NodeId],
) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(HOIST_CERT_HASH_TAG);
    h.write_bytes(before_hash.as_bytes());
    h.write_bytes(after_hash.as_bytes());
    h.write_u64(steps.len() as u64);
    for s in steps {
        h.write_u64(u64::from(s.node.0));
        h.write_u64(u64::from(s.from_region.0));
        h.write_u64(u64::from(s.to_region.0));
        h.write_u64(u64::from(s.from_depth));
        h.write_u64(u64::from(s.to_depth));
        match s.kind {
            HoistStepKind::InitOnce => h.write_tag(0),
            HoistStepKind::LoopInvariant {
                target_depth,
                lazy_guarded,
            } => {
                h.write_tag(1);
                h.write_u64(u64::from(target_depth));
                h.write_bool(lazy_guarded);
            }
        }
        h.write_u64(s.remapped_inputs as u64);
    }
    h.write_u64(known_non_zero_trip_loops.len() as u64);
    for &n in known_non_zero_trip_loops {
        h.write_u64(u64::from(n.0));
    }
    h.write_u64(discharged_fallible_nodes.len() as u64);
    for &n in discharged_fallible_nodes {
        h.write_u64(u64::from(n.0));
    }
    h.finish()
}

/// Independently verifies `cert` against `(before, after)` in strictly
/// iterative `O(V + E)` time and returns [`Grade::Proved`] on success.
///
/// # Errors
/// Fails closed with [`HoistCheckError`] on any hash mismatch, tampered digest,
/// unsafe hoist (impure, `@cryptosafe`, conditional-crossing, unproven zero-trip
/// fallible, loop-variant dependency), or structural replay mismatch.
pub fn verify_hoist_cert(
    before: &ZirModule,
    after: &ZirModule,
    cert: &HoistCert,
    interner: &Interner,
) -> Result<HoistAuditReport, HoistCheckError> {
    validate_module(before).map_err(HoistCheckError::InvalidBeforeModule)?;
    validate_module(after).map_err(HoistCheckError::InvalidAfterModule)?;

    let expected_digest = compute_hoist_cert_digest(
        cert.before_hash,
        cert.after_hash,
        &cert.steps,
        &cert.known_non_zero_trip_loops,
        &cert.discharged_fallible_nodes,
    );
    if expected_digest != cert.cert_digest {
        return Err(HoistCheckError::CertDigestMismatch);
    }

    let before_hash =
        alpha_hash_module(before, interner).map_err(HoistCheckError::InvalidBeforeModule)?;
    if before_hash != cert.before_hash {
        return Err(HoistCheckError::BeforeHashMismatch);
    }
    let after_hash =
        alpha_hash_module(after, interner).map_err(HoistCheckError::InvalidAfterModule)?;
    if after_hash != cert.after_hash {
        return Err(HoistCheckError::AfterHashMismatch);
    }

    let replayed = replay_and_verify_steps(before, cert)?;
    validate_module(&replayed).map_err(HoistCheckError::ReplayValidationFailed)?;
    let replayed_hash =
        alpha_hash_module(&replayed, interner).map_err(HoistCheckError::ReplayValidationFailed)?;
    if replayed_hash != after_hash {
        return Err(HoistCheckError::StructuralReplayMismatch);
    }

    Ok(HoistAuditReport {
        grade: Grade::Proved,
        steps_verified: cert.steps.len(),
        before_hash,
        after_hash,
        cert_digest: cert.cert_digest,
    })
}

pub(super) fn type_admits_atom(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Unknown | ZirType::Atom(_) => return true,
            ZirType::Union(arms) => stack.extend(arms.iter()),
            _ => {}
        }
    }
    false
}

const fn is_total_scalar_or_agg_prim(op: PrimOp) -> bool {
    use PrimOp as P;
    matches!(
        op,
        P::Add
            | P::Sub
            | P::Mul
            | P::Neg
            | P::Abs
            | P::Eq
            | P::Ne
            | P::Lt
            | P::Le
            | P::Gt
            | P::Ge
            | P::And
            | P::Or
            | P::Not
            | P::Xor
            | P::BitAnd
            | P::BitOr
            | P::BitXor
            | P::BitNot
            | P::TupleMake
            | P::ArrayMake
            | P::ArrayLen
            | P::ArrayPush
            | P::ArrayConcat
            | P::AtomWrap(_)
            | P::AtomIs(_)
            | P::IsAnyAtom
            | P::RecordMake
            | P::RecordWith(_)
            | P::CastToF64
            | P::CastToF32
            | P::CastFloatFormat
            | P::CastToStr
            | P::CastF32ToStr
            | P::KeypathShow
            | P::KeypathOrigin
            | P::KeypathOriginShow
            | P::KeypathShard
            | P::TargetHasIntrinsic(_)
    )
}

const fn is_total_coll_or_str_prim(op: PrimOp) -> bool {
    use PrimOp as P;
    matches!(
        op,
        P::MapMake
            | P::MapSet
            | P::MapRemove
            | P::MapLen
            | P::MapContains
            | P::MapKeys
            | P::MapValues
            | P::MapImage
            | P::SetMake
            | P::SetInsert
            | P::SetRemove
            | P::SetContains
            | P::SetLen
            | P::SetUnion
            | P::SetInter
            | P::SetDiff
            | P::BytesMake
            | P::BytesLen
            | P::BytesConcat
            | P::RangeMakeOpen
            | P::RangeLen
            | P::RangeContains
            | P::SeqMake
            | P::SeqConcat
            | P::SeqOrderedValues
            | P::StrLen
            | P::StrByteLen
            | P::StrBytes
            | P::StrSlice
            | P::StrCodepoints
            | P::StrSplit
            | P::StrJoin
            | P::StrLower
            | P::StrUpper
            | P::StrTrim
            | P::StrNfc
            | P::StrNfd
            | P::StrNfkc
            | P::StrNfkd
    )
}

pub(super) const fn is_fallible_kind(kind: NodeKind) -> bool {
    match kind {
        NodeKind::Const(_) => false,
        NodeKind::Prim(op) => !(is_total_scalar_or_agg_prim(op) || is_total_coll_or_str_prim(op)),
        _ => true,
    }
}

pub(super) fn is_node_fallible(module: &ZirModule, nid: NodeId, kind: NodeKind) -> bool {
    match kind {
        NodeKind::Const(_) => false,
        NodeKind::Prim(PrimOp::TupleGet(idx)) => {
            let inputs = module.node_inputs(nid).unwrap_or(&[]);
            !matches!(
                inputs,
                [v] if module.edge_fact(*v).is_some_and(|f| {
                    matches!(&f.ty, ZirType::Tuple(elems) if (idx as usize) < elems.len())
                })
            )
        }
        NodeKind::Prim(PrimOp::RecordGet(field)) => {
            let inputs = module.node_inputs(nid).unwrap_or(&[]);
            !matches!(
                inputs,
                [v] if module.edge_fact(*v).is_some_and(|f| {
                    matches!(
                        &f.ty,
                        ZirType::Record(fields) if fields.iter().any(|(sym, _)| *sym == field)
                    )
                })
            )
        }
        _ => is_fallible_kind(kind),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn is_fallible_kind_is_fail_closed() {
        assert!(!is_fallible_kind(NodeKind::Const(zed_zir::ConstId(0))));
        assert!(is_fallible_kind(NodeKind::Return));
    }
}
