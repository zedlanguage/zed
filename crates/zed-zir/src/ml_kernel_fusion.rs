//! Reduction-fusion, batch-lifting, and scan-checkpointing plan types for the
//! compiler-pushdown passes (re-exported through [`crate::ml_kernel`]).

use zed_hash::{Digest, Domain, Hasher};

use crate::ml_kernel::{BATCH_PLAN_TAG, MlKernelError, REDUCE_PLAN_TAG, SCAN_PLAN_TAG};
use crate::{FuncId, NodeId, ValueId};

/// Recognized multi-pass reduction chain over one shared buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReduceChainKind {
    /// `m = max(s)`, then `sum(f(s - m))` and `sum(f(s - m) * v)` (softmax / attention).
    SoftmaxWeighted,
    /// `mean = sum(h)`, then `sum((h - mean)^2)` (matmul epilogue + normalization).
    EpilogueNorm,
    /// Mutually independent reductions over the same buffer.
    Independent,
}

/// Fused execution schedule chosen for a [`ReduceFusionPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReduceSchedule {
    /// One pass per dependency level; the buffer is rematerialized in each
    /// pass so it is never stored (bit-identical to the source order).
    LeveledRemat,
    /// One pass per dependency level reading the stored buffer (bit-identical).
    LeveledBuffered,
    /// Single pass with online max rescaling (opt-in `@approx` only).
    OnlineRescale,
}

/// Leveled producer-consumer / multi-pass reduction fusion plan.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ReduceFusionPlan {
    /// Shared intermediate buffer read by every consumer.
    pub buffer: ValueId,
    /// Element-wise producer loop (`None` when the buffer is an opaque input).
    pub producer: Option<NodeId>,
    /// Consumer reduction loops in ascending node order.
    pub consumers: Vec<NodeId>,
    /// Dependency level of each consumer (parallel to [`Self::consumers`]).
    pub levels: Vec<u32>,
    /// Recognized chain kind.
    pub kind: ReduceChainKind,
    /// Chosen schedule.
    pub schedule: ReduceSchedule,
    /// Loop passes before fusion (producer + consumers).
    pub passes_before: u32,
    /// Loop passes after fusion.
    pub passes_after: u32,
    /// `true` when the intermediate buffer is never materialized.
    pub buffer_eliminated: bool,
    /// Cache/SRAM tile length of the fused loop.
    pub tile: u32,
    /// Enclosing loop depth (`1` = per-row buffer of an `O(N^2)` score matrix).
    pub nest_depth: u32,
}

impl ReduceFusionPlan {
    /// Validates level/pass invariants.
    ///
    /// # Errors
    /// Returns [`MlKernelError::InvalidFusion`] on empty consumers, mismatched
    /// levels, non-reducing pass counts, or inconsistent buffer elimination.
    pub fn validate(&self) -> Result<(), MlKernelError> {
        let reason = if self.consumers.is_empty() {
            Some("no consumers")
        } else if self.levels.len() != self.consumers.len() {
            Some("levels/consumers length mismatch")
        } else if self.passes_after == 0 || self.passes_after > self.passes_before {
            Some("fusion must not add passes")
        } else if self.buffer_eliminated != (self.schedule != ReduceSchedule::LeveledBuffered) {
            Some("buffer elimination contradicts schedule")
        } else if self.tile == 0 {
            Some("zero tile")
        } else {
            None
        };
        reason.map_or(Ok(()), |reason| {
            Err(MlKernelError::InvalidFusion { reason })
        })
    }

    /// Deterministic digest (independent of node and value numbering).
    #[must_use]
    pub fn digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(REDUCE_PLAN_TAG);
        h.write_u8(match self.kind {
            ReduceChainKind::SoftmaxWeighted => 1,
            ReduceChainKind::EpilogueNorm => 2,
            ReduceChainKind::Independent => 3,
        });
        h.write_u8(match self.schedule {
            ReduceSchedule::LeveledRemat => 1,
            ReduceSchedule::LeveledBuffered => 2,
            ReduceSchedule::OnlineRescale => 3,
        });
        h.write_bool(self.producer.is_some());
        h.write_slice(&self.levels, |h, l| h.write_u32(*l));
        h.write_u32(self.passes_before);
        h.write_u32(self.passes_after);
        h.write_bool(self.buffer_eliminated);
        h.write_u32(self.tile);
        h.write_u32(self.nest_depth);
        h.finish()
    }
}

/// Batch-lifting decision for a nested `fam` / loop pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LiftDecision {
    /// Interchange so the batch index drives contiguous SIMD lanes.
    LiftInward,
    /// The inner index is already unit-stride; vectorize in place.
    KeepContiguous,
}

/// `vmap`-style batch lifting plan over an outer batch loop and inner loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BatchLiftPlan {
    /// Outer (batch) loop.
    pub outer: NodeId,
    /// Inner (feature / contraction) loop.
    pub inner: NodeId,
    /// Element stride of the batch index in the dominant access.
    pub batch_stride: i64,
    /// Element stride of the inner index in the dominant access.
    pub inner_stride: i64,
    /// Lifting decision.
    pub decision: LiftDecision,
    /// SIMD lanes of the lifted loop.
    pub lanes: u32,
}

impl BatchLiftPlan {
    /// Deterministic digest (independent of node numbering).
    #[must_use]
    pub fn digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(BATCH_PLAN_TAG);
        h.write_i64(self.batch_stride);
        h.write_i64(self.inner_stride);
        h.write_bool(self.decision == LiftDecision::LiftInward);
        h.write_u32(self.lanes);
        h.finish()
    }
}

/// Physical dimension as exponents of the 7 SI base units
/// `(m, kg, s, A, K, mol, cd)`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PhysDim(pub [i8; 7]);

impl PhysDim {
    /// Dimensionless.
    pub const ONE: Self = Self([0; 7]);
    /// Length (`m`).
    pub const METER: Self = Self([1, 0, 0, 0, 0, 0, 0]);
    /// Time (`s`).
    pub const SECOND: Self = Self([0, 0, 1, 0, 0, 0, 0]);

    /// Product dimension (exponents add, saturating).
    #[must_use]
    pub fn times(self, other: Self) -> Self {
        let mut out = [0i8; 7];
        for (o, (a, b)) in out.iter_mut().zip(self.0.iter().zip(other.0.iter())) {
            *o = a.saturating_add(*b);
        }
        Self(out)
    }

    /// Quotient dimension (exponents subtract, saturating).
    #[must_use]
    pub fn per(self, other: Self) -> Self {
        let mut out = [0i8; 7];
        for (o, (a, b)) in out.iter_mut().zip(self.0.iter().zip(other.0.iter())) {
            *o = a.saturating_sub(*b);
        }
        Self(out)
    }

    /// Requires `self == expected`.
    ///
    /// # Errors
    /// Returns [`MlKernelError::UnitMismatch`] when the dimensions differ.
    pub fn expect(self, expected: Self) -> Result<Self, MlKernelError> {
        if self == expected {
            Ok(self)
        } else {
            Err(MlKernelError::UnitMismatch {
                expected,
                found: self,
            })
        }
    }

    fn hash_into(self, h: &mut Hasher) {
        for e in self.0 {
            h.write_i64(i64::from(e));
        }
    }
}

/// Revolve binomial-checkpointing plan for reverse-mode AD over a `scan` loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ScanCheckpointPlan {
    /// Scan loop in the primal function.
    pub theta: NodeId,
    /// Primal function differentiated by the AD site.
    pub primal: FuncId,
    /// Scan steps `T`.
    pub steps: u64,
    /// Checkpoint slots `s` (`ceil(log2 T)` by default).
    pub slots: u32,
    /// Total forward steps executed by the optimal Revolve schedule.
    pub forward_steps: u64,
    /// Dimension of the carried state (invariant across steps).
    pub state_dim: PhysDim,
    /// Dimension of the parameter gradient (`objective / parameter`).
    pub grad_dim: PhysDim,
}

impl ScanCheckpointPlan {
    /// Deterministic digest (independent of node and function numbering).
    #[must_use]
    pub fn digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(SCAN_PLAN_TAG);
        h.write_u64(self.steps);
        h.write_u32(self.slots);
        h.write_u64(self.forward_steps);
        self.state_dim.hash_into(&mut h);
        self.grad_dim.hash_into(&mut h);
        h.finish()
    }
}
