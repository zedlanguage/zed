//! Strictly linear `O(E)` fail-closed structural, domain-pruning, and
//! always-failing edit validator for [`PatchPlan`] and [`SplicePlan`]
//! (`design/03-04 §4.5`, `design/04-01:198-199`, `design/06-04:83-84`).

mod sim;

use thiserror::Error;
use zed_hash::FastHashSet;

use crate::error::ZirError;
use crate::patch::{
    PatchEditKind, PatchEditSpec, PatchKeyPresence, PatchOpKind, PatchPlan, PatchTargetKind,
    SplicePlan,
};
use crate::patch_dynamic::validate_dynamic_patch_plan;
use crate::rc_model::RcPlanError;

use self::sim::{RequiredAtoms, simulate_all_key_groups};

/// Typed validation, codec, lowering, and evaluation errors for `PatchPlan`/`SplicePlan`.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PatchPlanError {
    /// Edit slot index did not match its dense position in `plan.edits`.
    #[error("invalid edit slot: expected {expected}, got {got}")]
    InvalidEditSlot {
        /// Expected dense slot.
        expected: u32,
        /// Recorded slot.
        got: u32,
    },
    /// Edits were not strictly ascending in `(is_seq_end, key, rank)`.
    #[error("edit at slot {slot} violates strict ascending (is_seq_end, key, rank) order")]
    UnsortedOrDuplicateEdit {
        /// Offending slot.
        slot: u32,
    },
    /// `Patch` on a `RankArray` illegally used `#insert` or `#delete`.
    #[error("rank-level patch at slot {slot} forbids #insert and #delete; use splice")]
    RankLevelInsertDelete {
        /// Offending slot.
        slot: u32,
    },
    /// `Patch` on a `Seq` illegally used `#insert`.
    #[error("Seq patch at slot {slot} forbids #insert; use splice")]
    SeqPatchInsertRejected {
        /// Offending slot.
        slot: u32,
    },
    /// `Splice` targeted a non-positional collection (`Map` or `FunctionOverride`).
    #[error("splice is unsupported on target kind {target:?}")]
    SpliceUnsupportedTarget {
        /// Unsupported target.
        target: PatchTargetKind,
    },
    /// `SplicePlan` wrapper carried `PatchOpKind::Patch` instead of `Splice`.
    #[error("SplicePlan requires PatchOpKind::Splice")]
    ExpectedSpliceOp,
    /// `is_seq_end == true` used outside `(Splice, Seq)`.
    #[error("edit at slot {slot} uses #end outside Seq splice")]
    SeqEndOutsideSeqSplice {
        /// Offending slot.
        slot: u32,
    },
    /// `#end` tail gap carried a non-zero dummy `key` (must be `0`).
    #[error("Seq splice #end at slot {slot} must use canonical key 0, got {key}")]
    SeqEndNonZeroKey {
        /// Offending slot.
        slot: u32,
        /// Non-zero key.
        key: i64,
    },
    /// `#end` tail gap targeted by a non-`Insert` edit (`Set`/`Update`/`Delete`).
    #[error("Seq splice at #end (slot {slot}) allows only #insert")]
    SeqEndEntryEdit {
        /// Offending slot.
        slot: u32,
    },
    /// `Seq` `Splice` `#insert` omitted `insert_origin_key`.
    #[error("Seq splice #insert at slot {slot} is missing insert_origin_key")]
    MissingInsertOriginKey {
        /// Offending slot.
        slot: u32,
    },
    /// Non-`Seq-Splice-Insert` edit illegally carried `insert_origin_key`.
    #[error("edit at slot {slot} unexpectedly sets insert_origin_key")]
    UnexpectedInsertOriginKey {
        /// Offending slot.
        slot: u32,
    },
    /// Two `Seq` `Splice` `#insert` edits collided on the same `insert_origin_key`.
    #[error("duplicate Seq splice insert_origin_key {origin_key} at slot {slot}")]
    DuplicateInsertOriginKey {
        /// Offending slot.
        slot: u32,
        /// Colliding key.
        origin_key: i64,
    },
    /// Edit operand (`value` / `update_op`) did not match `kind`.
    #[error("edit at slot {slot} has malformed operand payload for kind {kind:?}")]
    MalformedEditPayload {
        /// Offending slot.
        slot: u32,
        /// Edit kind.
        kind: PatchEditKind,
    },
    /// Two edits targeting the same key claimed contradictory [`PatchKeyPresence`] bounds.
    #[error("contradictory key presence at slot {slot}: expected {expected:?}, got {got:?}")]
    InconsistentKeyPresence {
        /// Offending slot.
        slot: u32,
        /// Expected presence.
        expected: PatchKeyPresence,
        /// Got presence.
        got: PatchKeyPresence,
    },
    /// Static `RankArray` index fell outside proven bounds.
    #[error("edit at slot {slot} index {key} is statically out of bounds for len {len:?}")]
    StaticOutOfBounds {
        /// Offending slot.
        slot: u32,
        /// Static index.
        key: i64,
        /// Static length.
        len: Option<u64>,
    },
    /// Edit is statically guaranteed to fail (cannot succeed in any reachable runtime state).
    #[error("edit at slot {slot} ({kind:?}) is statically guaranteed to fail")]
    StaticallyAlwaysFailingEdit {
        /// Offending slot.
        slot: u32,
        /// Edit kind.
        kind: PatchEditKind,
    },
    /// `PatchDomainPrune` disagreed with statically possible/impossible failure atoms.
    #[error("invalid PatchDomainPrune metadata: {reason}")]
    InvalidDomainPrune {
        /// Diagnostic detail.
        reason: &'static str,
    },
    /// Dynamic RVSDG `PatchPlan` / `SplicePlan` violated structural or target-kind invariants.
    #[error("invalid dynamic patch specification: {reason}")]
    InvalidDynamicPatch {
        /// Diagnostic detail.
        reason: &'static str,
    },
    /// Dynamic `PatchPlan` version edges aliased each other or `delta_src`.
    #[error("dynamic patch version edge aliasing violation: {reason}")]
    VersionEdgeAliasing {
        /// Diagnostic detail.
        reason: &'static str,
    },
    /// Plan BLAKE3 digest did not match recomputed α-invariant digest.
    #[error("PatchPlan digest mismatch")]
    DigestMismatch,
    /// Binary codec decoding failed on malformed or truncated input.
    #[error("invalid PatchPlan binary payload: {reason}")]
    Codec {
        /// Decode error reason.
        reason: &'static str,
    },
    /// Deterministic parity evaluator or lowered ZIR VM encountered a runtime error.
    #[error("PatchPlan evaluation error: {reason}")]
    Eval {
        /// Evaluation error reason.
        reason: &'static str,
    },
    /// Underlying ZIR structural validation or builder error.
    #[error("ZIR error during patch lowering: {0}")]
    Zir(#[from] ZirError),
    /// Underlying Perceus RC planning or balance verification error.
    #[error("RC verification error during patch lowering: {0}")]
    RcPlan(#[from] RcPlanError),
}

/// Validates every structural, target-kind, static-bounds, always-failing-edit,
/// and domain-pruning invariant on `plan` in linear `O(E)` time.
pub fn validate_patch_plan(plan: &PatchPlan) -> Result<(), PatchPlanError> {
    if plan.op_kind == PatchOpKind::Splice
        && matches!(
            plan.target_kind,
            PatchTargetKind::Map | PatchTargetKind::FunctionOverride
        )
    {
        return Err(PatchPlanError::SpliceUnsupportedTarget {
            target: plan.target_kind,
        });
    }
    if let Some(spec) = &plan.dynamic_delta {
        return validate_dynamic_patch_plan(plan, spec);
    }
    let mut seen_origins: FastHashSet<i64> = FastHashSet::default();
    validate_edit_shapes_and_order(plan, &mut seen_origins)?;
    let mut req = RequiredAtoms::default();
    simulate_all_key_groups(plan, &mut req)?;
    validate_domain_prune(plan, &req)
}

/// Validates a [`SplicePlan`] wrapper and its underlying [`PatchPlan`].
pub fn validate_splice_plan(plan: &SplicePlan) -> Result<(), PatchPlanError> {
    if plan.inner.op_kind != PatchOpKind::Splice {
        return Err(PatchPlanError::ExpectedSpliceOp);
    }
    validate_patch_plan(&plan.inner)
}

fn validate_edit_shapes_and_order(
    plan: &PatchPlan,
    seen_origins: &mut FastHashSet<i64>,
) -> Result<(), PatchPlanError> {
    let mut prev_order: Option<(bool, i64, i64)> = None;
    for (idx, edit) in plan.edits.iter().enumerate() {
        let expected = u32::try_from(idx).unwrap_or(u32::MAX);
        if edit.slot != expected {
            return Err(PatchPlanError::InvalidEditSlot {
                expected,
                got: edit.slot,
            });
        }
        let cur_order = (edit.is_seq_end, edit.key, edit.rank);
        if let Some(prev) = prev_order
            && cur_order <= prev
        {
            return Err(PatchPlanError::UnsortedOrDuplicateEdit { slot: edit.slot });
        }
        prev_order = Some(cur_order);
        validate_single_edit_shape(plan, edit, seen_origins)?;
    }
    Ok(())
}

fn validate_single_edit_shape(
    plan: &PatchPlan,
    edit: &PatchEditSpec,
    seen_origins: &mut FastHashSet<i64>,
) -> Result<(), PatchPlanError> {
    let kind = edit.kind;
    let payload_ok = match kind {
        PatchEditKind::Set | PatchEditKind::Insert => {
            edit.value.is_some() && edit.update_op.is_none()
        }
        PatchEditKind::Delete => edit.value.is_none() && edit.update_op.is_none(),
        PatchEditKind::Update => edit.value.is_none() && edit.update_op.is_some(),
    };
    if !payload_ok {
        return Err(PatchPlanError::MalformedEditPayload {
            slot: edit.slot,
            kind,
        });
    }
    match (plan.op_kind, plan.target_kind, kind) {
        (
            PatchOpKind::Patch,
            PatchTargetKind::RankArray,
            PatchEditKind::Insert | PatchEditKind::Delete,
        ) => {
            return Err(PatchPlanError::RankLevelInsertDelete { slot: edit.slot });
        }
        (PatchOpKind::Patch, PatchTargetKind::Seq, PatchEditKind::Insert) => {
            return Err(PatchPlanError::SeqPatchInsertRejected { slot: edit.slot });
        }
        _ => {}
    }
    if edit.is_seq_end {
        if plan.op_kind != PatchOpKind::Splice || plan.target_kind != PatchTargetKind::Seq {
            return Err(PatchPlanError::SeqEndOutsideSeqSplice { slot: edit.slot });
        }
        if edit.key != 0 {
            return Err(PatchPlanError::SeqEndNonZeroKey {
                slot: edit.slot,
                key: edit.key,
            });
        }
        if kind != PatchEditKind::Insert {
            return Err(PatchPlanError::SeqEndEntryEdit { slot: edit.slot });
        }
    }
    validate_origin_key_field(plan, edit, seen_origins)?;
    validate_rank_bounds(plan, edit)
}

fn validate_origin_key_field(
    plan: &PatchPlan,
    edit: &PatchEditSpec,
    seen_origins: &mut FastHashSet<i64>,
) -> Result<(), PatchPlanError> {
    let is_seq_splice_insert = plan.op_kind == PatchOpKind::Splice
        && plan.target_kind == PatchTargetKind::Seq
        && edit.kind == PatchEditKind::Insert;
    if is_seq_splice_insert {
        let Some(origin_key) = edit.insert_origin_key else {
            return Err(PatchPlanError::MissingInsertOriginKey { slot: edit.slot });
        };
        if !seen_origins.insert(origin_key) {
            return Err(PatchPlanError::DuplicateInsertOriginKey {
                slot: edit.slot,
                origin_key,
            });
        }
    } else if edit.insert_origin_key.is_some() {
        return Err(PatchPlanError::UnexpectedInsertOriginKey { slot: edit.slot });
    }
    Ok(())
}

fn validate_rank_bounds(plan: &PatchPlan, edit: &PatchEditSpec) -> Result<(), PatchPlanError> {
    if plan.target_kind != PatchTargetKind::RankArray {
        return Ok(());
    }
    let bad = edit.key < 0
        || plan.static_target_len.is_some_and(|len| {
            let idx = edit.key as u64;
            if plan.op_kind == PatchOpKind::Splice && edit.kind == PatchEditKind::Insert {
                idx > len
            } else {
                idx >= len
            }
        });
    if bad {
        return Err(PatchPlanError::StaticOutOfBounds {
            slot: edit.slot,
            key: edit.key,
            len: plan.static_target_len,
        });
    }
    Ok(())
}

fn validate_domain_prune(plan: &PatchPlan, req: &RequiredAtoms) -> Result<(), PatchPlanError> {
    let dp = plan.domain_prune;
    let err = if (plan.op_kind == PatchOpKind::Splice
        || plan.target_kind == PatchTargetKind::RankArray)
        && dp.may_emit_exists
    {
        Some("#exists is impossible for splice or rank-array targets")
    } else if matches!(
        plan.target_kind,
        PatchTargetKind::Map | PatchTargetKind::FunctionOverride
    ) && dp.may_emit_oob
    {
        Some("#outOfBounds is impossible for Map or FunctionOverride targets")
    } else if req.exists && !dp.may_emit_exists {
        Some("cannot prune undischarged #exists atom")
    } else if req.missing && !dp.may_emit_missing {
        Some("cannot prune undischarged #missing atom")
    } else if req.oob && !dp.may_emit_oob {
        Some("cannot prune undischarged #outOfBounds atom")
    } else if req.updater_failure && !dp.has_any_failure_atom() {
        Some("cannot prune all failure atoms when #update emits an unrepaired failure atom")
    } else {
        None
    };
    err.map_or(Ok(()), |reason| {
        Err(PatchPlanError::InvalidDomainPrune { reason })
    })
}
