//! Fail-closed structural and soundness validator for [`FrameWindowPlan`].

use thiserror::Error;
use zed_intern::Interner;

use crate::error::ZirError;
use crate::facts::ZirType;
use crate::frames::{
    FrameAccessKind, FrameAccessSite, FrameBoundsProof, FrameVarWindowSpec, FrameWindowPlan,
};
use crate::rc_insert::RcPlanError;
use crate::theta::{ThetaRetentionSpec, ThetaStepCountSpec};
use crate::theta_validate::ThetaError;

/// Typed errors returned by [`FrameWindowPlan`] planning, validation, codec,
/// RVSDG lowering, and parity evaluation.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FramePlanError {
    /// Underlying `ThetaLoopPlan` validation or codec error.
    #[error("theta loop plan error: {0}")]
    Theta(#[from] ThetaError),
    /// `FixedRing(0)` or `BoundedHistory(0)` is forbidden (use `InPlaceZero` for 0 history).
    #[error("variable slot {slot} has zero {mode} retention capacity")]
    EmptyRetentionCapacity {
        /// Variable slot index.
        slot: u32,
        /// Invalid retention mode name.
        mode: &'static str,
    },
    /// Retention capacity is strictly smaller than `max_lookback`.
    #[error("variable slot {slot} retention capacity {cap} < max_lookback {max_lookback}")]
    RetentionBelowLookback {
        /// Variable slot index.
        slot: u32,
        /// Configured finite retention capacity.
        cap: u32,
        /// Maximum required lookback distance.
        max_lookback: u32,
    },
    /// `FullHistory` requires a proven static upper step bound.
    #[error("variable slot {slot} uses unbounded FullHistory without a proven step upper bound")]
    UnboundedFullHistory {
        /// Variable slot index.
        slot: u32,
    },
    /// Generation variable leaked `#skippedByBreak` sentinel flag or type.
    #[error("variable slot {slot} leaks #skippedByBreak sentinel into frame window")]
    SkippedSentinelLeak {
        /// Variable slot index.
        slot: u32,
    },
    /// Variable `slot` field is not densely numbered `0..vars.len()`.
    #[error("variable slot mismatch: expected {expected}, got {actual}")]
    SlotIndexMismatch {
        /// Expected dense slot index.
        expected: u32,
        /// Actual slot field value.
        actual: u32,
    },
    /// Access site references a `var_slot` outside `0..vars.len()`.
    #[error(
        "access site {site_idx} references out-of-range var_slot {var_slot} (vars={var_count})"
    )]
    OutOfRangeAccessSlot {
        /// Access site index.
        site_idx: usize,
        /// Out-of-range variable slot.
        var_slot: u32,
        /// Total variable count.
        var_count: usize,
    },
    /// Relative lookback distance `dist == 0` is invalid (`frames[-k]` requires `k >= 1`).
    #[error("access site {site_idx} has zero relative lookback distance")]
    ZeroRelativeLookback {
        /// Access site index.
        site_idx: usize,
    },
    /// `SliceLastK` width `k == 0` is invalid (`k >= 1` required).
    #[error("access site {site_idx} has zero SliceLastK width")]
    ZeroSliceWidth {
        /// Access site index.
        site_idx: usize,
    },
    /// `SliceLastK` width `k` exceeds the variable's configured retention capacity.
    #[error("access site {site_idx} SliceLastK width {k} exceeds retention capacity {retained}")]
    SliceExceedsRetention {
        /// Access site index.
        site_idx: usize,
        /// Requested trailing slice width.
        k: u32,
        /// Configured finite retention capacity (`0` for `InPlaceZero`).
        retained: u32,
    },
    /// `DynamicLookback` window `max_window == 0` is invalid (`max_window >= 1` required).
    #[error("access site {site_idx} has zero DynamicLookback max_window")]
    ZeroDynamicLookbackWindow {
        /// Access site index.
        site_idx: usize,
    },
    /// `DynamicLookback` `max_window` exceeds the variable's configured retention capacity.
    #[error(
        "access site {site_idx} DynamicLookback max_window {max_window} exceeds retention capacity {retained}"
    )]
    DynamicLookbackExceedsRetention {
        /// Access site index.
        site_idx: usize,
        /// Requested maximum dynamic lookback offset.
        max_window: u64,
        /// Configured finite retention capacity (`0` for `InPlaceZero`).
        retained: u32,
    },
    /// `DynamicLookback` `max_window` exceeds the signed 64-bit lowering bound (`i64::MAX`).
    #[error("access site {site_idx} DynamicLookback max_window {max_window} exceeds i64::MAX")]
    DynamicLookbackWindowOverflow {
        /// Access site index.
        site_idx: usize,
        /// Requested maximum dynamic lookback offset.
        max_window: u64,
    },
    /// `FrameBoundsProof::StaticallyProved` claim is not justified by retention/step bounds.
    #[error("access site {site_idx} makes unsound static guard-elision claim ({reason})")]
    UnsoundGuardElision {
        /// Access site index.
        site_idx: usize,
        /// Exact soundness violation reason.
        reason: &'static str,
    },
    /// Sentinel depth exceeds configured `max_lookback`.
    #[error(
        "variable slot {slot} sentinel_depth {sentinel_depth} exceeds max_lookback {max_lookback}"
    )]
    ExcessiveSentinelDepth {
        /// Variable slot index.
        slot: u32,
        /// Configured sentinel count.
        sentinel_depth: u32,
        /// Variable `max_lookback`.
        max_lookback: u32,
    },
    /// Plan digest did not match recomputed α-invariant BLAKE3 digest.
    #[error("frame window plan BLAKE3 digest mismatch")]
    DigestMismatch,
    /// Binary codec framing or anti-OOM decoding error.
    #[error("frame window codec error: {reason}")]
    Codec {
        /// Failure detail.
        reason: &'static str,
    },
    /// Emitted RVSDG module failed structural validation.
    #[error("lowered frame window ZIR failed validation: {0}")]
    Zir(#[from] ZirError),
    /// Emitted RVSDG module failed static Perceus RC verification.
    #[error("lowered frame window ZIR failed RC verification: {0}")]
    RcPlan(#[from] RcPlanError),
    /// Parity evaluation failed on invalid runtime state or ZIR structure.
    #[error("frame window evaluator error: {reason}")]
    Eval {
        /// Failure detail.
        reason: &'static str,
    },
}

/// Fail-closed structural and static-guard-elision validator for [`FrameWindowPlan`].
pub fn validate_frame_window_plan(
    plan: &FrameWindowPlan,
    interner: &Interner,
) -> Result<(), FramePlanError> {
    validate_frame_window_plan_with_sym(plan, interner.get("skippedByBreak"))
}

/// Fail-closed structural validator invoked by [`crate::validate_module`] without
/// requiring an [`Interner`].
pub(crate) fn validate_frame_window_plan_structural(
    plan: &FrameWindowPlan,
) -> Result<(), FramePlanError> {
    validate_frame_window_plan_with_sym(plan, None)
}

fn validate_frame_window_plan_with_sym(
    plan: &FrameWindowPlan,
    skipped_sym: Option<zed_intern::SymId>,
) -> Result<(), FramePlanError> {
    for (idx, var) in plan.vars.iter().enumerate() {
        let expected = u32::try_from(idx).unwrap_or(u32::MAX);
        if var.slot != expected {
            return Err(FramePlanError::SlotIndexMismatch {
                expected,
                actual: var.slot,
            });
        }
        validate_var_window(var, plan.step_count, skipped_sym)?;
    }
    for (site_idx, site) in plan.access_sites.iter().enumerate() {
        validate_access_site(
            site_idx,
            site,
            &plan.vars,
            plan.step_count,
            plan.has_break_checkpoints,
        )?;
    }
    Ok(())
}

fn validate_var_window(
    var: &FrameVarWindowSpec,
    step_count: ThetaStepCountSpec,
    skipped_sym: Option<zed_intern::SymId>,
) -> Result<(), FramePlanError> {
    if var.may_carry_skipped_sentinel || type_mentions_atom(&var.ty, skipped_sym) {
        return Err(FramePlanError::SkippedSentinelLeak { slot: var.slot });
    }
    if var.sentinel_depth > var.max_lookback {
        return Err(FramePlanError::ExcessiveSentinelDepth {
            slot: var.slot,
            sentinel_depth: var.sentinel_depth,
            max_lookback: var.max_lookback,
        });
    }
    match var.retention {
        ThetaRetentionSpec::FixedRing(0) => {
            return Err(FramePlanError::EmptyRetentionCapacity {
                slot: var.slot,
                mode: "FixedRing",
            });
        }
        ThetaRetentionSpec::BoundedHistory(0) => {
            return Err(FramePlanError::EmptyRetentionCapacity {
                slot: var.slot,
                mode: "BoundedHistory",
            });
        }
        ThetaRetentionSpec::FullHistory => {
            if !step_count.has_proven_upper_bound() {
                return Err(FramePlanError::UnboundedFullHistory { slot: var.slot });
            }
        }
        ThetaRetentionSpec::InPlaceZero
        | ThetaRetentionSpec::FixedRing(_)
        | ThetaRetentionSpec::BoundedHistory(_) => {
            let cap = var.retention.retained_frames().unwrap_or(0);
            if cap < var.max_lookback {
                return Err(FramePlanError::RetentionBelowLookback {
                    slot: var.slot,
                    cap,
                    max_lookback: var.max_lookback,
                });
            }
        }
    }
    Ok(())
}

fn validate_access_site(
    site_idx: usize,
    site: &FrameAccessSite,
    vars: &[FrameVarWindowSpec],
    step_count: ThetaStepCountSpec,
    has_break_checkpoints: bool,
) -> Result<(), FramePlanError> {
    let Some(var) = vars.get(site.var_slot as usize) else {
        return Err(FramePlanError::OutOfRangeAccessSlot {
            site_idx,
            var_slot: site.var_slot,
            var_count: vars.len(),
        });
    };
    match site.kind {
        FrameAccessKind::RelativeLookback { dist: 0 } => {
            return Err(FramePlanError::ZeroRelativeLookback { site_idx });
        }
        FrameAccessKind::SliceLastK { k: 0 } => {
            return Err(FramePlanError::ZeroSliceWidth { site_idx });
        }
        FrameAccessKind::SliceLastK { k } => {
            if !var.retention.covers_lookback(k) {
                return Err(FramePlanError::SliceExceedsRetention {
                    site_idx,
                    k,
                    retained: var.retention.retained_frames().unwrap_or(0),
                });
            }
        }
        FrameAccessKind::DynamicLookback { max_window: 0 } => {
            return Err(FramePlanError::ZeroDynamicLookbackWindow { site_idx });
        }
        FrameAccessKind::DynamicLookback { max_window } => {
            if max_window > i64::MAX as u64 {
                return Err(FramePlanError::DynamicLookbackWindowOverflow {
                    site_idx,
                    max_window,
                });
            }
            if let Some(cap) = var.retention.retained_frames()
                && max_window > u64::from(cap)
            {
                return Err(FramePlanError::DynamicLookbackExceedsRetention {
                    site_idx,
                    max_window,
                    retained: cap,
                });
            }
        }
        _ => {}
    }
    if site.bounds != FrameBoundsProof::StaticallyProved {
        return Ok(());
    }
    validate_static_guard_elision(site_idx, site, var, step_count, has_break_checkpoints)
}

fn validate_static_guard_elision(
    site_idx: usize,
    site: &FrameAccessSite,
    var: &FrameVarWindowSpec,
    step_count: ThetaStepCountSpec,
    has_break_checkpoints: bool,
) -> Result<(), FramePlanError> {
    let guaranteed_min_steps = if has_break_checkpoints {
        0
    } else {
        step_count.min_steps()
    };
    if site.min_step_at_site > guaranteed_min_steps {
        let reason = if has_break_checkpoints {
            "min_step_at_site > 0 cannot be statically proved across break checkpoints"
        } else {
            "min_step_at_site exceeds guaranteed minimum loop step count"
        };
        return Err(FramePlanError::UnsoundGuardElision { site_idx, reason });
    }
    let avail = site
        .min_step_at_site
        .saturating_add(u64::from(var.sentinel_depth));
    match site.kind {
        FrameAccessKind::RelativeLookback { dist } => {
            if !var.retention.covers_lookback(dist) {
                return Err(FramePlanError::UnsoundGuardElision {
                    site_idx,
                    reason: "relative lookback exceeds retention window capacity",
                });
            }
            if avail < u64::from(dist) {
                return Err(FramePlanError::UnsoundGuardElision {
                    site_idx,
                    reason: "min_step_at_site + sentinel_depth < lookback distance",
                });
            }
        }
        FrameAccessKind::AbsoluteIndex { gen_index } => {
            if has_break_checkpoints {
                return Err(FramePlanError::UnsoundGuardElision {
                    site_idx,
                    reason: "break checkpoints may truncate committed frames before absolute read",
                });
            }
            validate_abs_guard_elision(
                site_idx,
                gen_index,
                site.min_step_at_site,
                var.retention,
                step_count,
            )?;
        }
        FrameAccessKind::SliceLastK { k } => {
            if site.min_step_at_site < u64::from(k) {
                return Err(FramePlanError::UnsoundGuardElision {
                    site_idx,
                    reason: "min_step_at_site < SliceLastK width (sentinels do not pad slices)",
                });
            }
        }
        FrameAccessKind::DynamicLookback { max_window } => {
            if avail < max_window {
                return Err(FramePlanError::UnsoundGuardElision {
                    site_idx,
                    reason: "min_step_at_site + sentinel_depth < DynamicLookback max_window",
                });
            }
        }
    }
    Ok(())
}

fn validate_abs_guard_elision(
    site_idx: usize,
    gen_index: u64,
    min_step_at_site: u64,
    retention: ThetaRetentionSpec,
    step_count: ThetaStepCountSpec,
) -> Result<(), FramePlanError> {
    if gen_index >= min_step_at_site {
        return Err(FramePlanError::UnsoundGuardElision {
            site_idx,
            reason: "absolute generation index not proved < min_step_at_site",
        });
    }
    match retention {
        ThetaRetentionSpec::InPlaceZero => Err(FramePlanError::UnsoundGuardElision {
            site_idx,
            reason: "InPlaceZero retains zero historical frames",
        }),
        ThetaRetentionSpec::FullHistory => Ok(()),
        ThetaRetentionSpec::FixedRing(cap) | ThetaRetentionSpec::BoundedHistory(cap) => {
            let ThetaStepCountSpec::ExactConst(exact) = step_count else {
                return Err(FramePlanError::UnsoundGuardElision {
                    site_idx,
                    reason: "finite ring eviction requires exact step count to elide absolute guard",
                });
            };
            if gen_index < exact.saturating_sub(u64::from(cap)) {
                return Err(FramePlanError::UnsoundGuardElision {
                    site_idx,
                    reason: "absolute generation index may be evicted before read",
                });
            }
            Ok(())
        }
    }
}

/// Iteratively checks whether `root` contains `ZirType::Atom(Some(target))`.
fn type_mentions_atom(root: &ZirType, target: Option<zed_intern::SymId>) -> bool {
    let Some(target_sym) = target else {
        return false;
    };
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::Atom(Some(sym)) if *sym == target_sym => return true,
            ZirType::Tuple(xs) | ZirType::Union(xs) => stack.extend(xs.iter()),
            ZirType::Record(fs) => stack.extend(fs.iter().map(|(_, t)| t)),
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Function { params, results } => {
                stack.extend(params.iter());
                stack.extend(results.iter());
            }
            _ => {}
        }
    }
    false
}
