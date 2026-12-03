//! Per-key-group abstract state machine simulating `patch` and `splice` edit
//! chains in linear `O(E)` time (zero heap allocations) to enforce sticky
//! failure invariants and compute required failure-atom domain bounds.

use crate::patch::{
    PatchEditKind, PatchEditSpec, PatchKeyPresence, PatchOpKind, PatchPlan, PatchTargetKind,
    PatchUpdateOp,
};

use super::PatchPlanError;

#[derive(Clone, Copy, PartialEq, Eq)]
enum SimState {
    GuaranteedPresent,
    GuaranteedAbsent,
    GuaranteedFailed,
    Dynamic,
    PresentOrFailed,
    AbsentOrFailed,
}

#[derive(Default)]
pub(super) struct RequiredAtoms {
    pub(super) exists: bool,
    pub(super) missing: bool,
    pub(super) oob: bool,
    pub(super) updater_failure: bool,
}

const fn always_failing(edit: &PatchEditSpec) -> PatchPlanError {
    PatchPlanError::StaticallyAlwaysFailingEdit {
        slot: edit.slot,
        kind: edit.kind,
    }
}

impl SimState {
    const fn from_presence(p: PatchKeyPresence) -> Self {
        match p {
            PatchKeyPresence::GuaranteedPresent => Self::GuaranteedPresent,
            PatchKeyPresence::GuaranteedAbsent => Self::GuaranteedAbsent,
            PatchKeyPresence::Dynamic => Self::Dynamic,
        }
    }

    fn step_patch(
        self,
        edit: &PatchEditSpec,
        key_exists: &mut bool,
        key_missing: &mut bool,
        key_updater_fail: &mut bool,
    ) -> Result<Self, PatchPlanError> {
        let fail_atom = matches!(edit.update_op, Some(PatchUpdateOp::EmitFailureAtom(_)));
        match (edit.kind, self) {
            (PatchEditKind::Set, _) => {
                (*key_exists, *key_missing, *key_updater_fail) = (false, false, false);
                Ok(Self::GuaranteedPresent)
            }
            (PatchEditKind::Insert, Self::GuaranteedAbsent) => Ok(Self::GuaranteedPresent),
            (PatchEditKind::Insert, Self::Dynamic) => {
                *key_exists = true;
                Ok(Self::PresentOrFailed)
            }
            (PatchEditKind::Insert, Self::AbsentOrFailed) => Ok(Self::PresentOrFailed),
            (PatchEditKind::Delete, Self::GuaranteedPresent) => Ok(Self::GuaranteedAbsent),
            (PatchEditKind::Delete, Self::Dynamic) => {
                *key_missing = true;
                Ok(Self::AbsentOrFailed)
            }
            (PatchEditKind::Delete, Self::PresentOrFailed) => Ok(Self::AbsentOrFailed),
            (
                PatchEditKind::Update,
                Self::GuaranteedPresent | Self::Dynamic | Self::PresentOrFailed,
            ) => {
                if self == Self::Dynamic {
                    *key_missing = true;
                }
                if fail_atom {
                    *key_updater_fail = true;
                    Ok(Self::GuaranteedFailed)
                } else if self == Self::GuaranteedPresent {
                    Ok(Self::GuaranteedPresent)
                } else {
                    Ok(Self::PresentOrFailed)
                }
            }
            _ => Err(always_failing(edit)),
        }
    }

    fn step_splice_entry(
        self,
        edit: &PatchEditSpec,
        key_updater_fail: &mut bool,
    ) -> Result<Self, PatchPlanError> {
        let fail_atom = matches!(edit.update_op, Some(PatchUpdateOp::EmitFailureAtom(_)));
        match (edit.kind, self) {
            (PatchEditKind::Insert, _) => Ok(self),
            (PatchEditKind::Set, _) => {
                *key_updater_fail = false;
                Ok(Self::GuaranteedPresent)
            }
            (PatchEditKind::Delete, Self::GuaranteedPresent) => Ok(Self::GuaranteedAbsent),
            (PatchEditKind::Update, Self::GuaranteedPresent) => {
                if fail_atom {
                    *key_updater_fail = true;
                    Ok(Self::GuaranteedFailed)
                } else {
                    Ok(Self::GuaranteedPresent)
                }
            }
            _ => Err(always_failing(edit)),
        }
    }
}

pub(super) fn simulate_all_key_groups(
    plan: &PatchPlan,
    req: &mut RequiredAtoms,
) -> Result<(), PatchPlanError> {
    if plan.target_kind == PatchTargetKind::RankArray
        && plan.static_target_len.is_none()
        && !plan.edits.is_empty()
    {
        req.oob = true;
    }
    let mut i = 0usize;
    while i < plan.edits.len() {
        let key_id = (plan.edits[i].is_seq_end, plan.edits[i].key);
        let start = i;
        while i < plan.edits.len() && (plan.edits[i].is_seq_end, plan.edits[i].key) == key_id {
            i += 1;
        }
        let group = &plan.edits[start..i];
        check_uniform_presence(group)?;
        match plan.op_kind {
            PatchOpKind::Patch => simulate_patch_group(plan.target_kind, group, req)?,
            PatchOpKind::Splice => simulate_splice_group(plan.target_kind, group, req)?,
        }
    }
    Ok(())
}

fn check_uniform_presence(group: &[PatchEditSpec]) -> Result<(), PatchPlanError> {
    let expected = group[0].presence;
    if let Some(bad) = group[1..].iter().find(|e| e.presence != expected) {
        return Err(PatchPlanError::InconsistentKeyPresence {
            slot: bad.slot,
            expected,
            got: bad.presence,
        });
    }
    Ok(())
}

fn simulate_patch_group(
    target_kind: PatchTargetKind,
    group: &[PatchEditSpec],
    req: &mut RequiredAtoms,
) -> Result<(), PatchPlanError> {
    if target_kind == PatchTargetKind::RankArray
        && matches!(
            group[0].presence,
            PatchKeyPresence::GuaranteedAbsent | PatchKeyPresence::Dynamic
        )
    {
        req.oob = true;
    }
    let mut state = SimState::from_presence(group[0].presence);
    let (mut key_exists, mut key_missing, mut key_updater_fail) = (false, false, false);
    for edit in group {
        state = state.step_patch(
            edit,
            &mut key_exists,
            &mut key_missing,
            &mut key_updater_fail,
        )?;
    }
    req.exists |= key_exists;
    if target_kind != PatchTargetKind::RankArray {
        req.missing |= key_missing;
    }
    req.updater_failure |= key_updater_fail;
    Ok(())
}

fn simulate_splice_group(
    target_kind: PatchTargetKind,
    group: &[PatchEditSpec],
    req: &mut RequiredAtoms,
) -> Result<(), PatchPlanError> {
    if target_kind == PatchTargetKind::Seq && !group[0].is_seq_end {
        match group[0].presence {
            PatchKeyPresence::GuaranteedAbsent => return Err(always_failing(&group[0])),
            PatchKeyPresence::Dynamic => req.missing = true,
            PatchKeyPresence::GuaranteedPresent => {}
        }
    }
    if target_kind == PatchTargetKind::RankArray
        && group.iter().any(|e| e.kind != PatchEditKind::Insert)
        && matches!(
            group[0].presence,
            PatchKeyPresence::GuaranteedAbsent | PatchKeyPresence::Dynamic
        )
    {
        req.oob = true;
    }
    let mut state = SimState::GuaranteedPresent;
    let mut key_updater_fail = false;
    for edit in group {
        state = state.step_splice_entry(edit, &mut key_updater_fail)?;
    }
    req.updater_failure |= key_updater_fail;
    Ok(())
}
