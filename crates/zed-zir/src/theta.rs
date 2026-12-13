//! Canonical RVSDG `Theta`-loop plans, validation, α-invariant BLAKE3 content
//! addressing, lossless binary codec, structured RVSDG lowering, and iterative
//! reference/ZIR parity evaluation (`design/03-04 §4.1–§4.4, §4.6`,
//! `design/05-01`, `R4-01a/gen-zir`).

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::facts::ZirType;

pub use crate::theta_codec::{
    THETA_CODEC_MAGIC, THETA_CODEC_VERSION, decode_theta_plan, encode_theta_plan,
};
pub use crate::theta_eval::{
    ThetaBreakTrigger, ThetaEvalInput, ThetaEvalResult, ThetaExitReason, ThetaFrameSnapshot,
    ThetaVal, eval_theta_plan_ref,
};
pub use crate::theta_hash::{
    THETA_LOWER_HASH_TAG, THETA_PLAN_HASH_TAG, compute_theta_lowered_digest,
    compute_theta_plan_digest,
};
pub use crate::theta_interp::eval_lowered_theta_zir;
pub use crate::theta_lower::{ThetaLoweredIr, lower_theta_plan_to_zir};
pub use crate::theta_validate::{ThetaError, validate_theta_plan};

/// High-level source construct represented by a [`ThetaLoopPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ThetaLoopKind {
    /// Time-ordered generation `loop` (`Gen -> T`).
    GenLoop,
    /// `for` loop containing `while`, `until`, or `break;` stops (sequential).
    ForWithStops,
    /// Stop-free or Presburger-counted `for` loop eligible for parallel `fam`.
    ForParallelFam,
}

impl ThetaLoopKind {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::GenLoop => 1,
            Self::ForWithStops => 2,
            Self::ForParallelFam => 3,
        }
    }

    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::GenLoop),
            2 => Some(Self::ForWithStops),
            3 => Some(Self::ForParallelFam),
            _ => None,
        }
    }
}

/// Physical retention window backing one generation variable (`design/03-04 §4.6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ThetaRetentionSpec {
    /// Window `0`: every old read precedes write `x'`, enabling static in-place overwrite.
    InPlaceZero,
    /// Fixed ring buffer retaining the last `k >= 1` historical frames.
    FixedRing(u32),
    /// Explicit `with bound(n)` bounded history retaining the last `n` frames.
    BoundedHistory(u32),
    /// Full history retained across all iterations (valid only with a proven upper bound).
    FullHistory,
}

impl ThetaRetentionSpec {
    /// Returns the finite retained frame count, or `None` for [`Self::FullHistory`].
    #[must_use]
    pub const fn retained_frames(self) -> Option<u32> {
        match self {
            Self::InPlaceZero => Some(0),
            Self::FixedRing(k) | Self::BoundedHistory(k) => Some(k),
            Self::FullHistory => None,
        }
    }

    /// Returns `true` when this retention window covers static lookback distance `dist`.
    #[must_use]
    pub const fn covers_lookback(self, dist: u32) -> bool {
        match self.retained_frames() {
            Some(cap) => cap >= dist,
            None => true,
        }
    }

    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::InPlaceZero => 1,
            Self::FixedRing(_) => 2,
            Self::BoundedHistory(_) => 3,
            Self::FullHistory => 4,
        }
    }
}

/// Generation-variable slot descriptor inside a [`ThetaLoopPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThetaGenVarSpec {
    /// Zero-based dense slot index (`0..gen_vars.len()`).
    pub slot: u32,
    /// Committed un-skipped ZIR value type `T`.
    pub ty: ZirType,
    /// `true` when hidden from frames and loop results via `local`.
    pub local: bool,
    /// `true` when declared `with carryForward` (implicit `x' = x` fallback).
    pub carry_forward: bool,
    /// Maximum static lookback distance (`0` if reads precede write, `k` for `frames[t - k]`).
    pub max_lookback: u32,
    /// Physical retention window strategy for this variable.
    pub retention: ThetaRetentionSpec,
    /// Invariant flag: MUST be `false` (generation variables never hold `#skippedByBreak`).
    pub may_carry_skipped_sentinel: bool,
    /// Optional debug name (ignored by α-invariant BLAKE3 hashing).
    pub debug_name: Option<SymId>,
}

/// Step-local binding slot descriptor inside a [`ThetaLoopPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThetaStepLocalSpec {
    /// Zero-based dense slot index (`0..step_locals.len()`).
    pub slot: u32,
    /// Base computed ZIR type `T` (before any `#skippedByBreak` / `#outOfBounds` union).
    pub ty: ZirType,
    /// `true` when hidden from frames and loop results via `local`.
    pub local: bool,
    /// Earliest checkpoint closure level `k` (`Some(1)` means in `U_1`, `None` means outside all `U_k`).
    pub checkpoint_level: Option<u32>,
    /// `true` iff a `break;` at an earlier checkpoint can skip this binding (producing `#skippedByBreak`).
    pub skippable: bool,
    /// Optional interned `#skippedByBreak` atom handle (debug/lowering convenience; not hashed by raw `SymId`).
    pub skipped_sentinel_atom: Option<SymId>,
    /// `true` iff this binding depends only on `t` and outer scope (zero gen-var/frame reads).
    pub key_only: bool,
    /// Optional debug name (ignored by α-invariant BLAKE3 hashing).
    pub debug_name: Option<SymId>,
}

/// Execution timing of a loop stop guard (`design/03-04 §4.3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ThetaStopKind {
    /// Pre-step `while` guard over frame `t - 1` and `t` (may stop at `t = 0` with `0` steps).
    WhileBefore,
    /// Post-step `until` guard over frame `t - 1` and primed frame `t` (runs `>= 1` step if no `while`).
    UntilAfter,
}

impl ThetaStopKind {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::WhileBefore => 1,
            Self::UntilAfter => 2,
        }
    }

    pub(crate) const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::WhileBefore),
            2 => Some(Self::UntilAfter),
            _ => None,
        }
    }
}

/// Stop guard descriptor inside a [`ThetaLoopPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ThetaStopSpec {
    /// Pre-step (`WhileBefore`) vs post-step (`UntilAfter`).
    pub kind: ThetaStopKind,
    /// `true` when this stop lies in Presburger arithmetic.
    pub is_presburger: bool,
    /// `true` when this guard may evaluate to a loose failure atom `#a`.
    pub can_bubble_atom: bool,
    /// `true` when this guard reads primed frame-`t` variables (legal only on `UntilAfter`).
    pub reads_primed: bool,
}

/// Ordered break-checkpoint barrier level `k` (`1..=max_level`) representing `U_k \ U_{k-1}`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThetaCheckpointSlot {
    /// 1-based strictly monotone checkpoint barrier level.
    pub level: u32,
    /// Number of `break;` statements firing at this barrier (`>= 1`).
    pub break_count: u32,
    /// Ordered dense step-local slot indices entering `U_level \ U_{level - 1}`.
    pub new_step_locals: Vec<u32>,
    /// Earlier checkpoint levels (`< level`) on which this barrier depends.
    pub depends_on_levels: Vec<u32>,
    /// Invariant flag: MUST be `false` (Theorem 1 forbids primed reads in any break closure).
    pub reads_primed: bool,
}

/// Presburger closed-form or runtime-tested step-count descriptor (`design/03-04 §4.4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ThetaStepCountSpec {
    /// Exact compile-time constant step count `c >= 0`.
    ExactConst(u64),
    /// Presburger piecewise-linear closed form with lower bound `min_steps`.
    PresburgerSymbolic {
        /// Guaranteed minimum executed steps (`0` for `while`, `1` for `until`-only).
        min_steps: u64,
        /// `true` when a static symbolic upper bound is proven.
        has_upper_bound: bool,
    },
    /// Exact cardinality of a stop-free `for` generator domain.
    DomainLen {
        /// Guaranteed minimum executed steps.
        min_steps: u64,
    },
    /// Data-dependent or non-Presburger runtime stop (no speculation outside `@cryptosafe`).
    RuntimeTested {
        /// Guaranteed minimum executed steps (`0` when `while` present, `1` for `until`-only).
        min_steps: u64,
    },
}

impl ThetaStepCountSpec {
    /// Returns `true` when step count is statically counted (no runtime-tested stops).
    #[must_use]
    pub const fn is_statically_counted(self) -> bool {
        !self.has_runtime_stops()
    }

    /// Returns `true` when runtime-tested stops prevent speculative execution.
    #[must_use]
    pub const fn has_runtime_stops(self) -> bool {
        matches!(self, Self::RuntimeTested { .. })
    }

    /// Returns `true` when a proven static upper bound exists (allowing `FullHistory`).
    #[must_use]
    pub const fn has_proven_upper_bound(self) -> bool {
        match self {
            Self::ExactConst(_) | Self::DomainLen { .. } => true,
            Self::PresburgerSymbolic {
                has_upper_bound, ..
            } => has_upper_bound,
            Self::RuntimeTested { .. } => false,
        }
    }

    /// Returns the guaranteed minimum step count.
    #[must_use]
    pub const fn min_steps(self) -> u64 {
        match self {
            Self::ExactConst(c) => c,
            Self::PresburgerSymbolic { min_steps, .. }
            | Self::DomainLen { min_steps }
            | Self::RuntimeTested { min_steps } => min_steps,
        }
    }

    /// Returns `true` when the loop may execute zero iterations.
    #[must_use]
    pub const fn may_be_zero(self) -> bool {
        self.min_steps() == 0
    }

    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::ExactConst(_) => 1,
            Self::PresburgerSymbolic { .. } => 2,
            Self::DomainLen { .. } => 3,
            Self::RuntimeTested { .. } => 4,
        }
    }
}

/// Key-only parallel `fam` split metadata (`design/03-04 §4.4`, Law 15).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ThetaKeyOnlySplit {
    /// `true` iff key-only step-locals execute concurrently as a `fam` across counted steps.
    pub enabled: bool,
    /// Ordered step-local slot indices split into the parallel `fam` phase.
    pub key_only_slots: Vec<u32>,
    /// Optional public padded bound permitting `@cryptosafe` masked speculation.
    pub cryptosafe_padded_bound: Option<u64>,
}

/// Certified multi-dimensional hyperplane wavefront schedule carried on a
/// [`ThetaLoopPlan`] (`W5`), preserving the solver's primitive integer normal
/// and constant dependence vectors for downstream tiled wavefront codegen.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThetaWavefrontSpec {
    /// Primitive integer hyperplane normal `n ∈ Z^d` satisfying `n · d_k >= 1`
    /// (e.g. `[1, 1]` for anti-diagonal wavefront `w(i, j) = i + j`).
    pub normal: Vec<i64>,
    /// Deduplicated canonical constant dependence vectors `d_k = p - p_src`
    /// (e.g. `[[0, 1], [1, 0], [1, 1]]`).
    pub dependence_vectors: Vec<Vec<i64>>,
}

/// Complete canonical RVSDG `Theta`-loop plan descriptor with α-invariant digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThetaLoopPlan {
    /// Source loop kind (`GenLoop`, `ForWithStops`, `ForParallelFam`).
    pub kind: ThetaLoopKind,
    /// Ordered generation-variable slots carried across iterations.
    pub gen_vars: Vec<ThetaGenVarSpec>,
    /// Ordered top-level step-local binding slots.
    pub step_locals: Vec<ThetaStepLocalSpec>,
    /// Pre-step `while` and post-step `until` stop descriptors.
    pub stops: Vec<ThetaStopSpec>,
    /// Ordered break-checkpoint barriers `U_1 ⊆ U_2 ⊆ ... ⊆ U_k`.
    pub checkpoints: Vec<ThetaCheckpointSlot>,
    /// Presburger closed-form or runtime-tested step count specification.
    pub step_count: ThetaStepCountSpec,
    /// Explicit runtime `with bound(n)` demanded by external `::frames` reads.
    pub demanded_bound: Option<u32>,
    /// Key-only parallel `fam` split metadata (Law 15).
    pub key_only_split: ThetaKeyOnlySplit,
    /// `true` when the loop binds an explicit step index `t`.
    pub has_step_index: bool,
    /// Optional certified multi-dimensional hyperplane wavefront schedule (`W5`).
    pub wavefront: Option<ThetaWavefrontSpec>,
    /// Optional debug loop name (ignored by α-invariant BLAKE3 hashing).
    pub loop_debug_name: Option<SymId>,
    /// Optional source span (ignored by α-invariant BLAKE3 hashing).
    pub span: Span,
    /// α-invariant framed BLAKE3-256 digest (`Domain::Zir`).
    pub digest: Digest,
}

impl ThetaLoopPlan {
    /// Constructs a [`ThetaLoopPlan`] and computes its canonical α-invariant BLAKE3 digest.
    #[must_use]
    #[expect(
        clippy::too_many_arguments,
        reason = "canonical ThetaLoopPlan constructor mirrors all normative loop-plan fields"
    )]
    pub fn new(
        kind: ThetaLoopKind,
        gen_vars: Vec<ThetaGenVarSpec>,
        step_locals: Vec<ThetaStepLocalSpec>,
        stops: Vec<ThetaStopSpec>,
        checkpoints: Vec<ThetaCheckpointSlot>,
        step_count: ThetaStepCountSpec,
        demanded_bound: Option<u32>,
        key_only_split: ThetaKeyOnlySplit,
        has_step_index: bool,
        loop_debug_name: Option<SymId>,
        span: Span,
        interner: &Interner,
    ) -> Self {
        let mut plan = Self {
            kind,
            gen_vars,
            step_locals,
            stops,
            checkpoints,
            step_count,
            demanded_bound,
            key_only_split,
            has_step_index,
            wavefront: None,
            loop_debug_name,
            span,
            digest: Digest::from_bytes([0; 32]),
        };
        plan.digest = plan.compute_digest(interner);
        plan
    }

    /// Attaches a certified [`ThetaWavefrontSpec`] and recomputes the α-invariant digest.
    #[must_use]
    pub fn with_wavefront(mut self, wavefront: ThetaWavefrontSpec, interner: &Interner) -> Self {
        self.wavefront = Some(wavefront);
        self.digest = self.compute_digest(interner);
        self
    }

    /// Recomputes the α-invariant framed BLAKE3 digest (ignoring debug names and spans).
    #[must_use]
    pub fn compute_digest(&self, interner: &Interner) -> Digest {
        compute_theta_plan_digest(self, interner)
    }

    /// Returns `true` iff [`Self::digest`] matches [`Self::compute_digest`].
    #[must_use]
    pub fn verify_digest(&self, interner: &Interner) -> bool {
        self.digest == self.compute_digest(interner)
    }

    /// Returns the maximum checkpoint level `k` (`0` when no `break;` statements exist).
    #[must_use]
    pub fn max_checkpoint_level(&self) -> u32 {
        self.checkpoints.last().map_or(0, |cp| cp.level)
    }

    /// Returns `true` iff at least one pre-step `while` guard is present.
    #[must_use]
    pub fn has_while_guards(&self) -> bool {
        self.stops
            .iter()
            .any(|s| s.kind == ThetaStopKind::WhileBefore)
    }

    /// Returns `true` iff at least one post-step `until` guard is present.
    #[must_use]
    pub fn has_until_guards(&self) -> bool {
        self.stops
            .iter()
            .any(|s| s.kind == ThetaStopKind::UntilAfter)
    }

    /// Returns `true` iff at least one break checkpoint barrier exists.
    #[must_use]
    pub const fn has_breaks(&self) -> bool {
        !self.checkpoints.is_empty()
    }

    /// Returns `true` iff this loop may execute zero iterations (`::len == 0`).
    #[must_use]
    pub fn may_run_zero_steps(&self) -> bool {
        self.has_while_guards() || self.step_count.may_be_zero()
    }
}
