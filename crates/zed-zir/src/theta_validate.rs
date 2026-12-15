//! Linear `O(G + L + K + E)` structural & semantic validation for [`ThetaLoopPlan`]
//! (`design/03-04 §4.1–§4.4, §4.6`).

use thiserror::Error;
use zed_ds::BitSet;

use crate::error::ZirError;
use crate::rc_model::RcPlanError;
use crate::theta::{ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec, ThetaStopKind};

/// Typed validation, codec, lowering, and evaluation errors for RVSDG `Theta` loops.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ThetaError {
    /// Generation-variable slot index did not match its dense position.
    #[error("invalid generation-variable slot: expected {expected}, got {got}")]
    InvalidGenVarSlot {
        /// Expected dense slot index.
        expected: u32,
        /// Recorded slot index.
        got: u32,
    },
    /// Generation variable illegally marked as carrying `#skippedByBreak`.
    #[error("generation variable slot {slot} cannot carry #skippedByBreak sentinel")]
    GenVarCarriesSkippedSentinel {
        /// Offending generation-variable slot.
        slot: u32,
    },
    /// Retention window is smaller than the variable's required static lookback distance.
    #[error(
        "generation variable slot {slot} requires lookback {lookback}, but retention is {retained}"
    )]
    RetentionTooSmall {
        /// Offending generation-variable slot.
        slot: u32,
        /// Required lookback distance.
        lookback: u32,
        /// Declared retained frame count.
        retained: u32,
    },
    /// Retention window is smaller than the loop's explicit `with bound(n)`.
    #[error(
        "generation variable slot {slot} retention {retained} is below demanded bound {demanded}"
    )]
    RetentionBelowDemandedBound {
        /// Offending generation-variable slot.
        slot: u32,
        /// Demanded `with bound(n)` frame count.
        demanded: u32,
        /// Declared retained frame count.
        retained: u32,
    },
    /// `FullHistory` retention requires a statically proven upper step bound.
    #[error(
        "generation variable slot {slot} requests FullHistory without a proven step upper bound"
    )]
    FullHistoryWithoutUpperBound {
        /// Offending generation-variable slot.
        slot: u32,
    },
    /// `FixedRing(0)` is malformed (use `InPlaceZero` for window `0`).
    #[error("generation variable slot {slot} uses FixedRing(0); use InPlaceZero instead")]
    ZeroFixedRing {
        /// Offending generation-variable slot.
        slot: u32,
    },
    /// Step-local slot index did not match its dense position.
    #[error("invalid step-local slot: expected {expected}, got {got}")]
    InvalidStepLocalSlot {
        /// Expected dense slot index.
        expected: u32,
        /// Recorded slot index.
        got: u32,
    },
    /// Step-local belonging to checkpoint closure `U_1` was illegally marked skippable.
    #[error("step-local slot {slot} is in U_1 and must be marked non-skippable")]
    U1BindingMarkedSkippable {
        /// Offending step-local slot.
        slot: u32,
    },
    /// Step-local was marked skippable even though the loop contains zero checkpoints.
    #[error("step-local slot {slot} is marked skippable on a break-free loop")]
    SkippableWithoutBreaks {
        /// Offending step-local slot.
        slot: u32,
    },
    /// Step-local outside `U_1` on a loop with breaks must be marked skippable.
    #[error("step-local slot {slot} outside U_1 (level {level:?}) must be marked skippable")]
    PostBreakLocalNotSkippable {
        /// Offending step-local slot.
        slot: u32,
        /// Declared checkpoint level (`None` or `Some(k >= 2)`).
        level: Option<u32>,
    },
    /// Checkpoint levels must form a strictly monotone sequence `1..=k`.
    #[error("checkpoint barrier level must be monotone 1..=k: expected {expected}, got {got}")]
    InvalidCheckpointLevel {
        /// Expected 1-based level.
        expected: u32,
        /// Recorded level.
        got: u32,
    },
    /// Checkpoint barrier declared zero `break;` statements.
    #[error("checkpoint level {level} must contain at least one break")]
    EmptyCheckpointLevel {
        /// Offending checkpoint level.
        level: u32,
    },
    /// Checkpoint dependency points to an invalid or non-earlier level (`dep == 0 || dep >= level`).
    #[error("checkpoint level {level} has cyclic or out-of-order dependency on level {dep}")]
    CyclicCheckpointDep {
        /// Dependent checkpoint level.
        level: u32,
        /// Invalid dependency level.
        dep: u32,
    },
    /// Theorem 1 violation: primed variable referenced in a break checkpoint closure.
    #[error("checkpoint level {level} illegally reads primed generation state")]
    PrimedReadInCheckpoint {
        /// Offending checkpoint level.
        level: u32,
    },
    /// Pre-step `while` guard illegally marked as reading primed frame-`t` variables.
    #[error("pre-step while guard at index {stop_index} cannot read primed variables")]
    PrimedReadInWhileGuard {
        /// Index into [`ThetaLoopPlan::stops`].
        stop_index: usize,
    },
    /// Checkpoint referenced a step-local slot index out of bounds.
    #[error("checkpoint level {level} references out-of-bounds step-local slot {slot}")]
    CheckpointSlotOutOfBounds {
        /// Checkpoint level.
        level: u32,
        /// Invalid slot index.
        slot: u32,
    },
    /// Same step-local appeared in multiple disjoint delta closures `U_k \ U_{k-1}`.
    #[error(
        "step-local slot {slot} assigned to both checkpoint level {first_level} and {second_level}"
    )]
    DuplicateCheckpointBinding {
        /// Duplicate step-local slot.
        slot: u32,
        /// Earlier checkpoint level.
        first_level: u32,
        /// Duplicate checkpoint level.
        second_level: u32,
    },
    /// `step_locals[slot].checkpoint_level` disagreed with `checkpoints`.
    #[error("step-local slot {slot} checkpoint level mismatch: expected {expected:?}, got {got:?}")]
    CheckpointBindingLevelMismatch {
        /// Mismatched step-local slot.
        slot: u32,
        /// Level implied by [`ThetaLoopPlan::checkpoints`].
        expected: Option<u32>,
        /// Level recorded on [`crate::theta::ThetaStepLocalSpec`].
        got: Option<u32>,
    },
    /// Key-only parallel `fam` split is forbidden on runtime-tested stops without `@cryptosafe`.
    #[error(
        "key-only parallel fam split is disallowed with runtime-tested stops outside @cryptosafe"
    )]
    KeyOnlySplitWithRuntimeStops,
    /// Key-only split enabled with zero slots.
    #[error("key-only parallel fam split is enabled with no key-only slots")]
    KeyOnlySplitEmpty,
    /// Key-only split referenced an invalid, duplicate, or non-key-only slot.
    #[error("key-only split references invalid or non-key-only step-local slot {slot}")]
    KeyOnlySplitInvalidSlot {
        /// Offending slot index.
        slot: u32,
    },
    /// `until`-only loop (no `while` guard) cannot declare zero minimum steps.
    #[error("until-only loop without pre-step while guard must run at least 1 step")]
    UntilOnlyZeroMinSteps,
    /// Checkpoint level `k >= 2` must explicitly depend on previous checkpoint level `k - 1`.
    #[error("checkpoint level {level} is missing required dependency on previous level {prev}")]
    MissingPrevCheckpointDep {
        /// Dependent checkpoint level (`>= 2`).
        level: u32,
        /// Required predecessor level (`level - 1`).
        prev: u32,
    },
    /// `ForParallelFam` loop illegally declares runtime stops or break checkpoints.
    #[error("ForParallelFam loop cannot carry runtime stops, non-Presburger guards, or breaks")]
    ForParallelFamHasRuntimeStops,
    /// Attached hyperplane wavefront schedule violates rank or causality invariants.
    #[error("invalid ThetaWavefrontSpec: {reason}")]
    InvalidWavefront {
        /// Human-readable wavefront validation failure reason.
        reason: &'static str,
    },
    /// Plan digest did not match its recomputed α-invariant BLAKE3 hash.
    #[error("ThetaLoopPlan digest mismatch")]
    DigestMismatch,
    /// Binary codec decoding failed due to malformed or truncated input.
    #[error("invalid ThetaLoopPlan binary payload: {reason}")]
    Codec {
        /// Human-readable decode failure reason.
        reason: &'static str,
    },
    /// Reference evaluator or ZIR interpreter hit an invalid runtime input or step limit.
    #[error("Theta evaluation error: {reason}")]
    Eval {
        /// Human-readable evaluation error reason.
        reason: &'static str,
    },
    /// Underlying ZIR builder or structural validation failed.
    #[error("ZIR error during Theta lowering: {0}")]
    Zir(#[from] ZirError),
    /// Underlying Perceus RC planning or balance verification failed.
    #[error("RC verification error during Theta lowering: {0}")]
    RcPlan(#[from] RcPlanError),
}

/// Validates every structural, checkpoint-DAG, retention, and Law-15 key-only
/// invariant on `plan` in linear `O(G + L + K + E)` time.
pub fn validate_theta_plan(plan: &ThetaLoopPlan) -> Result<(), ThetaError> {
    validate_stops_and_step_count(plan)?;
    validate_gen_vars(plan)?;
    let assigned_level = validate_checkpoints(plan)?;
    validate_step_locals(plan, &assigned_level)?;
    validate_key_only_split(plan)?;
    validate_wavefront(plan)?;
    Ok(())
}

fn validate_wavefront(plan: &ThetaLoopPlan) -> Result<(), ThetaError> {
    let Some(wf) = &plan.wavefront else {
        return Ok(());
    };
    if wf.normal.is_empty() || wf.normal.iter().all(|&c| c == 0) {
        return Err(ThetaError::InvalidWavefront {
            reason: "wavefront normal must be non-empty and non-zero",
        });
    }
    for dep in &wf.dependence_vectors {
        if dep.len() != wf.normal.len() {
            return Err(ThetaError::InvalidWavefront {
                reason: "dependence vector rank does not match wavefront normal",
            });
        }
        let mut dot: i128 = 0;
        for (&n, &d) in wf.normal.iter().zip(dep.iter()) {
            let prod =
                i128::from(n)
                    .checked_mul(i128::from(d))
                    .ok_or(ThetaError::InvalidWavefront {
                        reason: "wavefront causality dot product overflow",
                    })?;
            dot = dot.checked_add(prod).ok_or(ThetaError::InvalidWavefront {
                reason: "wavefront causality dot product overflow",
            })?;
        }
        if dot < 1 {
            return Err(ThetaError::InvalidWavefront {
                reason: "dependence vector violates causality (n . d < 1)",
            });
        }
    }
    Ok(())
}

fn validate_stops_and_step_count(plan: &ThetaLoopPlan) -> Result<(), ThetaError> {
    let mut has_non_presburger_stop = false;
    for (idx, stop) in plan.stops.iter().enumerate() {
        if stop.kind == ThetaStopKind::WhileBefore && stop.reads_primed {
            return Err(ThetaError::PrimedReadInWhileGuard { stop_index: idx });
        }
        if !stop.is_presburger {
            has_non_presburger_stop = true;
        }
    }
    if plan.kind == ThetaLoopKind::ForParallelFam
        && (plan.has_breaks() || plan.step_count.has_runtime_stops() || has_non_presburger_stop)
    {
        return Err(ThetaError::ForParallelFamHasRuntimeStops);
    }
    if plan.has_until_guards() && !plan.has_while_guards() && plan.step_count.min_steps() == 0 {
        return Err(ThetaError::UntilOnlyZeroMinSteps);
    }
    Ok(())
}

fn validate_gen_vars(plan: &ThetaLoopPlan) -> Result<(), ThetaError> {
    let has_upper = plan.step_count.has_proven_upper_bound();
    let demanded = plan.demanded_bound.unwrap_or(0);
    for (idx, gv) in plan.gen_vars.iter().enumerate() {
        let expected = u32::try_from(idx).unwrap_or(u32::MAX);
        if gv.slot != expected {
            return Err(ThetaError::InvalidGenVarSlot {
                expected,
                got: gv.slot,
            });
        }
        if gv.may_carry_skipped_sentinel {
            return Err(ThetaError::GenVarCarriesSkippedSentinel { slot: gv.slot });
        }
        if matches!(gv.retention, ThetaRetentionSpec::FixedRing(0)) {
            return Err(ThetaError::ZeroFixedRing { slot: gv.slot });
        }
        if matches!(gv.retention, ThetaRetentionSpec::FullHistory) && !has_upper {
            return Err(ThetaError::FullHistoryWithoutUpperBound { slot: gv.slot });
        }
        if let Some(retained) = gv.retention.retained_frames() {
            if retained < gv.max_lookback {
                return Err(ThetaError::RetentionTooSmall {
                    slot: gv.slot,
                    lookback: gv.max_lookback,
                    retained,
                });
            }
            if !gv.local && demanded > 0 && retained < demanded {
                return Err(ThetaError::RetentionBelowDemandedBound {
                    slot: gv.slot,
                    demanded,
                    retained,
                });
            }
        }
    }
    Ok(())
}

fn validate_checkpoints(plan: &ThetaLoopPlan) -> Result<Vec<Option<u32>>, ThetaError> {
    let mut assigned = vec![None; plan.step_locals.len()];
    let mut seen_deps = BitSet::with_capacity(plan.checkpoints.len() + 1);
    for (idx, cp) in plan.checkpoints.iter().enumerate() {
        let expected = u32::try_from(idx + 1).unwrap_or(u32::MAX);
        if cp.level != expected {
            return Err(ThetaError::InvalidCheckpointLevel {
                expected,
                got: cp.level,
            });
        }
        if cp.break_count == 0 {
            return Err(ThetaError::EmptyCheckpointLevel { level: cp.level });
        }
        if cp.reads_primed {
            return Err(ThetaError::PrimedReadInCheckpoint { level: cp.level });
        }
        seen_deps.clear();
        for &dep in &cp.depends_on_levels {
            if dep == 0 || dep >= cp.level || !seen_deps.insert(dep as usize) {
                return Err(ThetaError::CyclicCheckpointDep {
                    level: cp.level,
                    dep,
                });
            }
        }
        if cp.level >= 2 && !seen_deps.contains((cp.level - 1) as usize) {
            return Err(ThetaError::MissingPrevCheckpointDep {
                level: cp.level,
                prev: cp.level - 1,
            });
        }
        for &slot in &cp.new_step_locals {
            let slot_idx = slot as usize;
            let Some(entry) = assigned.get_mut(slot_idx) else {
                return Err(ThetaError::CheckpointSlotOutOfBounds {
                    level: cp.level,
                    slot,
                });
            };
            if let Some(first_level) = *entry {
                return Err(ThetaError::DuplicateCheckpointBinding {
                    slot,
                    first_level,
                    second_level: cp.level,
                });
            }
            *entry = Some(cp.level);
        }
    }
    Ok(assigned)
}

fn validate_step_locals(
    plan: &ThetaLoopPlan,
    assigned_level: &[Option<u32>],
) -> Result<(), ThetaError> {
    let has_breaks = plan.has_breaks();
    for (idx, sl) in plan.step_locals.iter().enumerate() {
        let expected_slot = u32::try_from(idx).unwrap_or(u32::MAX);
        if sl.slot != expected_slot {
            return Err(ThetaError::InvalidStepLocalSlot {
                expected: expected_slot,
                got: sl.slot,
            });
        }
        let expected_level = assigned_level[idx];
        if sl.checkpoint_level != expected_level {
            return Err(ThetaError::CheckpointBindingLevelMismatch {
                slot: sl.slot,
                expected: expected_level,
                got: sl.checkpoint_level,
            });
        }
        if !has_breaks {
            if sl.skippable {
                return Err(ThetaError::SkippableWithoutBreaks { slot: sl.slot });
            }
        } else if sl.checkpoint_level == Some(1) {
            if sl.skippable {
                return Err(ThetaError::U1BindingMarkedSkippable { slot: sl.slot });
            }
        } else if !sl.skippable {
            return Err(ThetaError::PostBreakLocalNotSkippable {
                slot: sl.slot,
                level: sl.checkpoint_level,
            });
        }
    }
    Ok(())
}

fn validate_key_only_split(plan: &ThetaLoopPlan) -> Result<(), ThetaError> {
    let split = &plan.key_only_split;
    if !split.enabled {
        return Ok(());
    }
    if split.key_only_slots.is_empty() {
        return Err(ThetaError::KeyOnlySplitEmpty);
    }
    let has_runtime = plan.step_count.has_runtime_stops()
        || plan.has_breaks()
        || plan.stops.iter().any(|s| !s.is_presburger);
    if has_runtime && split.cryptosafe_padded_bound.is_none() {
        return Err(ThetaError::KeyOnlySplitWithRuntimeStops);
    }
    let mut seen = BitSet::with_capacity(plan.step_locals.len());
    for &slot in &split.key_only_slots {
        let slot_idx = slot as usize;
        let Some(sl) = plan.step_locals.get(slot_idx) else {
            return Err(ThetaError::KeyOnlySplitInvalidSlot { slot });
        };
        if !sl.key_only || !seen.insert(slot_idx) {
            return Err(ThetaError::KeyOnlySplitInvalidSlot { slot });
        }
    }
    Ok(())
}
