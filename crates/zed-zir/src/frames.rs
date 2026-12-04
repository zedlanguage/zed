//! ZIR frame-window planner, fail-closed validator, α-invariant BLAKE3 content
//! addressing, anti-OOM binary codec, structured RVSDG lowering, and parity
//! evaluator (`design/03-04 §4.1–§4.6`, `R4-01b/frame-ring`).

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::facts::ZirType;
use crate::theta::{ThetaLoopPlan, ThetaRetentionSpec, ThetaStepCountSpec, validate_theta_plan};

pub use crate::frames_codec::{
    FRAME_CODEC_MAGIC, FRAME_CODEC_VERSION, decode_frame_window_plan, encode_frame_window_plan,
};
pub use crate::frames_eval::{
    FrameEvalInput, FrameEvalResult, FrameEvalVal, eval_frame_plan_ref, eval_lowered_frame_zir,
};
pub use crate::frames_hash::{
    FRAME_LOWER_HASH_TAG, FRAME_PLAN_HASH_TAG, compute_frame_lowered_digest,
    compute_frame_window_digest,
};
pub use crate::frames_lower::{FrameLoweredIr, lower_frame_window_to_zir};
pub use crate::frames_validate::{FramePlanError, validate_frame_window_plan};

/// Kind of window access performed at one [`FrameAccessSite`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FrameAccessKind {
    /// Relative negative lookback `frames[-dist]` (`dist >= 1`).
    RelativeLookback {
        /// Distance back from the current step (`>= 1`).
        dist: u32,
    },
    /// Absolute committed generation lookup `frames[gen_index]`.
    AbsoluteIndex {
        /// Zero-based committed step index.
        gen_index: u64,
    },
    /// Bounded trailing history slice `::frames with bound(k)`.
    SliceLastK {
        /// Maximum number of trailing frames retained by this read site (`>= 1`).
        k: u32,
    },
    /// Tier-2/3 bounded dynamic lookback `frames[t - k]` where runtime `k` lies in `1..=max_window`.
    DynamicLookback {
        /// Maximum dynamic lookback offset (`1 <= max_window <= retention`).
        max_window: u64,
    },
}

impl FrameAccessKind {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::RelativeLookback { .. } => 1,
            Self::AbsoluteIndex { .. } => 2,
            Self::SliceLastK { .. } => 3,
            Self::DynamicLookback { .. } => 4,
        }
    }
}

/// Static bounds-check elision proof attached to a [`FrameAccessSite`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FrameBoundsProof {
    /// Statically proved in-window (`t + sentinel_depth >= k` or proved in-range `g`),
    /// permitting zero-check RVSDG lowering without a runtime `#outOfBounds` `Gamma`.
    StaticallyProved,
    /// Not statically proved in-window; lowering MUST emit an explicit guarded
    /// bounds check returning `#outOfBounds` on out-of-window access.
    RuntimeGuarded,
}

impl FrameBoundsProof {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::StaticallyProved => 1,
            Self::RuntimeGuarded => 2,
        }
    }

    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::StaticallyProved),
            2 => Some(Self::RuntimeGuarded),
            _ => None,
        }
    }
}

/// One indexed read or bounded slice site against a variable's frame window.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FrameAccessSite {
    /// Target generation-variable slot index (`0..vars.len()`).
    pub var_slot: u32,
    /// Access form (`frames[-dist]`, `frames[gen_index]`, or `slice_last_k`).
    pub kind: FrameAccessKind,
    /// Whether `#outOfBounds` runtime guarding can be statically elided.
    pub bounds: FrameBoundsProof,
    /// Statically guaranteed minimum committed step count `t` reaching this site.
    pub min_step_at_site: u64,
    /// Source span (ignored by α-invariant BLAKE3 hashing).
    pub span: Span,
}

/// Per-variable retention-window specification inside a [`FrameWindowPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameVarWindowSpec {
    /// Zero-based dense generation-variable slot index (`0..vars.len()`).
    pub slot: u32,
    /// Committed un-skipped ZIR value type `T`.
    pub ty: ZirType,
    /// `true` when hidden from frame records via `local`.
    pub local: bool,
    /// Maximum static lookback distance required by readers of this variable.
    pub max_lookback: u32,
    /// Physical retention strategy (`InPlaceZero`, `FixedRing(k)`, `BoundedHistory(n)`, `FullHistory`).
    pub retention: ThetaRetentionSpec,
    /// Number of preloaded negative boundary sentinel frames (`0..=max_lookback`).
    pub sentinel_depth: u32,
    /// Invariant flag: MUST be `false` (generation variables never carry `#skippedByBreak`).
    pub may_carry_skipped_sentinel: bool,
    /// Optional debug variable name (ignored by α-invariant BLAKE3 hashing).
    pub debug_name: Option<SymId>,
}

/// Canonical ZIR frame-window plan synthesized from a [`ThetaLoopPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FrameWindowPlan {
    /// Ordered per-variable retention windows (`0..vars.len()`).
    pub vars: Vec<FrameVarWindowSpec>,
    /// Exact or runtime-tested loop step-count summary.
    pub step_count: ThetaStepCountSpec,
    /// Optional loop-wide `::frames with bound(n)` demanded history bound.
    pub demanded_bound: Option<u32>,
    /// `true` when the enclosing loop contains `break;` checkpoints.
    pub has_break_checkpoints: bool,
    /// Planned frame-window read/slice sites with static guard-elision proofs.
    pub access_sites: Vec<FrameAccessSite>,
    /// Framed α-invariant BLAKE3-256 digest (`Domain::Zir`).
    pub digest: Digest,
    /// Source span (ignored by α-invariant BLAKE3 hashing).
    pub span: Span,
}

impl FrameWindowPlan {
    /// Constructs, hashes, and fail-closed validates a [`FrameWindowPlan`].
    pub fn new(
        vars: Vec<FrameVarWindowSpec>,
        step_count: ThetaStepCountSpec,
        demanded_bound: Option<u32>,
        has_break_checkpoints: bool,
        access_sites: Vec<FrameAccessSite>,
        span: Span,
        interner: &Interner,
    ) -> Result<Self, FramePlanError> {
        let mut plan = Self {
            vars,
            step_count,
            demanded_bound,
            has_break_checkpoints,
            access_sites,
            digest: Digest::from_bytes([0u8; 32]),
            span,
        };
        plan.digest = compute_frame_window_digest(&plan, interner);
        validate_frame_window_plan(&plan, interner)?;
        Ok(plan)
    }

    /// Synthesizes a validated [`FrameWindowPlan`] from a checked [`ThetaLoopPlan`]
    /// and a list of requested `(var_slot, kind, min_step_at_site, span)` read sites,
    /// automatically inferring sound static `#outOfBounds` guard elision.
    pub fn from_theta_plan(
        theta: &ThetaLoopPlan,
        requested_sites: &[(u32, FrameAccessKind, u64, Span)],
        interner: &Interner,
    ) -> Result<Self, FramePlanError> {
        validate_theta_plan(theta)?;
        let has_break_checkpoints = !theta.checkpoints.is_empty();
        let guaranteed_min_steps = if has_break_checkpoints {
            0
        } else {
            theta.step_count.min_steps()
        };
        let vars: Vec<FrameVarWindowSpec> = theta
            .gen_vars
            .iter()
            .map(|gv| {
                let sentinel_depth =
                    infer_var_sentinel_depth(gv.slot, gv.max_lookback, requested_sites);
                FrameVarWindowSpec {
                    slot: gv.slot,
                    ty: gv.ty.clone(),
                    local: gv.local,
                    max_lookback: gv.max_lookback,
                    retention: gv.retention,
                    sentinel_depth,
                    may_carry_skipped_sentinel: gv.may_carry_skipped_sentinel,
                    debug_name: gv.debug_name,
                }
            })
            .collect();
        let mut access_sites = Vec::with_capacity(requested_sites.len());
        for &(var_slot, kind, min_step_at_site, span) in requested_sites {
            let Some(var) = vars.get(var_slot as usize) else {
                return Err(FramePlanError::OutOfRangeAccessSlot {
                    site_idx: access_sites.len(),
                    var_slot,
                    var_count: vars.len(),
                });
            };
            let effective_min_step = min_step_at_site.min(guaranteed_min_steps);
            let bounds = infer_bounds_proof_with_breaks(
                var.retention,
                theta.step_count,
                has_break_checkpoints,
                var.sentinel_depth,
                effective_min_step,
                kind,
            );
            access_sites.push(FrameAccessSite {
                var_slot,
                kind,
                bounds,
                min_step_at_site: effective_min_step,
                span,
            });
        }
        Self::new(
            vars,
            theta.step_count,
            theta.demanded_bound,
            has_break_checkpoints,
            access_sites,
            theta.span,
            interner,
        )
    }

    /// Returns `true` iff `self.digest` matches the recomputed α-invariant BLAKE3 digest.
    #[must_use]
    pub fn verify_digest(&self, interner: &Interner) -> bool {
        self.digest == compute_frame_window_digest(self, interner)
    }
}

fn infer_var_sentinel_depth(
    slot: u32,
    max_lookback: u32,
    requested_sites: &[(u32, FrameAccessKind, u64, Span)],
) -> u32 {
    if max_lookback == 0 {
        return 0;
    }
    if requested_sites.is_empty() {
        return max_lookback;
    }
    let mut needed = 0u64;
    for &(site_slot, kind, min_step, _) in requested_sites {
        if site_slot == slot {
            match kind {
                FrameAccessKind::RelativeLookback { dist } => {
                    needed = needed.max(u64::from(dist).saturating_sub(min_step));
                }
                FrameAccessKind::SliceLastK { k } => {
                    needed = needed.max(u64::from(k).saturating_sub(min_step));
                }
                FrameAccessKind::DynamicLookback { max_window } => {
                    needed = needed.max(max_window.saturating_sub(min_step));
                }
                FrameAccessKind::AbsoluteIndex { .. } => {}
            }
        }
    }
    let clamped = needed.min(u64::from(max_lookback));
    u32::try_from(clamped).unwrap_or(max_lookback)
}

const fn infer_bounds_proof_with_breaks(
    retention: ThetaRetentionSpec,
    step_count: ThetaStepCountSpec,
    has_break_checkpoints: bool,
    sentinel_depth: u32,
    min_step_at_site: u64,
    kind: FrameAccessKind,
) -> FrameBoundsProof {
    if has_break_checkpoints
        && (min_step_at_site > 0 || matches!(kind, FrameAccessKind::AbsoluteIndex { .. }))
    {
        return FrameBoundsProof::RuntimeGuarded;
    }
    infer_bounds_proof(
        retention,
        step_count,
        sentinel_depth,
        min_step_at_site,
        kind,
    )
}

/// Computes whether `#outOfBounds` runtime guarding can be soundly elided for one access site.
#[must_use]
pub const fn infer_bounds_proof(
    retention: ThetaRetentionSpec,
    step_count: ThetaStepCountSpec,
    sentinel_depth: u32,
    min_step_at_site: u64,
    kind: FrameAccessKind,
) -> FrameBoundsProof {
    if min_step_at_site > step_count.min_steps() {
        return FrameBoundsProof::RuntimeGuarded;
    }
    match kind {
        FrameAccessKind::RelativeLookback { dist } => {
            if dist >= 1
                && retention.covers_lookback(dist)
                && min_step_at_site.saturating_add(sentinel_depth as u64) >= dist as u64
            {
                FrameBoundsProof::StaticallyProved
            } else {
                FrameBoundsProof::RuntimeGuarded
            }
        }
        FrameAccessKind::AbsoluteIndex { gen_index } => {
            if gen_index >= min_step_at_site {
                return FrameBoundsProof::RuntimeGuarded;
            }
            match retention {
                ThetaRetentionSpec::InPlaceZero => FrameBoundsProof::RuntimeGuarded,
                ThetaRetentionSpec::FullHistory => FrameBoundsProof::StaticallyProved,
                ThetaRetentionSpec::FixedRing(cap) | ThetaRetentionSpec::BoundedHistory(cap) => {
                    if let ThetaStepCountSpec::ExactConst(exact) = step_count
                        && cap > 0
                        && gen_index >= exact.saturating_sub(cap as u64)
                    {
                        FrameBoundsProof::StaticallyProved
                    } else {
                        FrameBoundsProof::RuntimeGuarded
                    }
                }
            }
        }
        FrameAccessKind::SliceLastK { k } => {
            if k >= 1 && retention.covers_lookback(k) && min_step_at_site >= k as u64 {
                FrameBoundsProof::StaticallyProved
            } else {
                FrameBoundsProof::RuntimeGuarded
            }
        }
        FrameAccessKind::DynamicLookback { max_window } => {
            let valid_w = max_window >= 1 && max_window <= i64::MAX as u64;
            let covered = match retention {
                ThetaRetentionSpec::InPlaceZero => false,
                ThetaRetentionSpec::FullHistory => valid_w,
                ThetaRetentionSpec::FixedRing(cap) | ThetaRetentionSpec::BoundedHistory(cap) => {
                    valid_w && max_window <= cap as u64
                }
            };
            if covered && min_step_at_site.saturating_add(sentinel_depth as u64) >= max_window {
                FrameBoundsProof::StaticallyProved
            } else {
                FrameBoundsProof::RuntimeGuarded
            }
        }
    }
}
