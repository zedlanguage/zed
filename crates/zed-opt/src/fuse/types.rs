//! Public configuration, exported [`FusePlan`] metadata, statistics, and
//! combined pipeline types for Weld builder loop fusion (`R3-03a2/weld-fuse`).

use zed_verify::{BuilderKind, VerifyCert};
use zed_zir::{NodeId, ZirModule};

use crate::fold_plan::{Determinism, FoldPlan};
use crate::laws::{LawConfig, LawStats, LawWitness, OptLevel};

/// Fusion orientation recorded on [`FusePlan`] for downstream replay verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FusionDirection {
    /// Producer-consumer vertical pipeline fusion (with deforestation).
    Vertical,
    /// Multi-consumer horizontal loop fusion sharing one input traversal.
    Horizontal,
}

/// Deterministic configuration for the Weld builder loop fusion engine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FuseConfig {
    /// Optimization level (`OptLevel::Fast` activates §8 `--debug` suppression).
    pub opt_level: OptLevel,
    /// Numerical determinism policy (defaults to strict `Determinism::BitIdentical`).
    pub determinism: Determinism,
    /// Maximum outer fixpoint rounds (`0` performs no fusion).
    pub max_passes: usize,
    /// Global hard cap on total fusions applied across all passes.
    pub max_fusions: usize,
    /// Enables horizontal multi-consumer fusion over shared producers.
    pub enable_horizontal: bool,
    /// Enables [`BuilderKind::Appender`] fusion.
    pub enable_appender: bool,
    /// Enables [`BuilderKind::Merger`] fusion.
    pub enable_merger: bool,
    /// Enables [`BuilderKind::DictMerger`] fusion.
    pub enable_dict_merger: bool,
    /// Enables [`BuilderKind::GroupMerger`] fusion.
    pub enable_group_merger: bool,
    /// Enables [`BuilderKind::VecMerger`] fusion.
    pub enable_vec_merger: bool,
}

impl Default for FuseConfig {
    fn default() -> Self {
        Self {
            opt_level: OptLevel::Release,
            determinism: Determinism::BitIdentical,
            max_passes: 4,
            max_fusions: 4_096,
            enable_horizontal: true,
            enable_appender: true,
            enable_merger: true,
            enable_dict_merger: true,
            enable_group_merger: true,
            enable_vec_merger: true,
        }
    }
}

impl FuseConfig {
    /// Returns a release configuration enabling all 5 Weld builders and horizontal fusion.
    #[must_use]
    pub fn release() -> Self {
        Self::default()
    }

    /// Returns a `--debug` (`OptLevel::Fast`) configuration suppressing loop fusion per §8.
    #[must_use]
    pub fn debug_fast() -> Self {
        Self {
            opt_level: OptLevel::Fast,
            ..Self::default()
        }
    }

    /// Returns `true` iff `builder` is enabled in this configuration.
    #[must_use]
    pub const fn is_builder_enabled(&self, builder: BuilderKind) -> bool {
        match builder {
            BuilderKind::Appender => self.enable_appender,
            BuilderKind::Merger => self.enable_merger,
            BuilderKind::DictMerger => self.enable_dict_merger,
            BuilderKind::GroupMerger => self.enable_group_merger,
            BuilderKind::VecMerger => self.enable_vec_merger,
        }
    }
}

/// Exported per-fusion plan metadata for downstream verification (`R3-03b2/fuse-check`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FusePlan {
    /// Index of the corresponding rewrite step in [`FusePassResult::cert`].
    pub step_index: usize,
    /// Weld builder kind synthesized for this fused loop.
    pub builder: BuilderKind,
    /// Whether this step fused vertically or horizontally.
    pub direction: FusionDirection,
    /// Strictly ascending producer node IDs in the step's `before` graph.
    pub producers: Vec<u32>,
    /// Strictly ascending consumer node IDs in the step's `before` graph.
    pub consumers: Vec<u32>,
    /// Compacted [`NodeId`] of the fused `Theta` node in the step's `after` graph.
    pub fused: NodeId,
    /// Remapped [`NodeId`] of the fused `Theta` node in the final returned module
    /// (or `None` if absorbed by a later fusion step).
    pub final_fused: Option<NodeId>,
    /// Eliminated intermediate producer node IDs in the step's `before` graph.
    pub deforested_intermediates: Vec<u32>,
    /// `true` iff any fused `Reindex` stage carried a layout-preserving bijection.
    pub has_layout_bijection: bool,
    /// `true` iff every fused layout bijection satisfied `is_affine_layout_bijection()`.
    pub is_affine_layout: bool,
    /// `true` iff linear stride-stepping was permitted (strictly `false` on Entry-10 XOR swizzles).
    pub linear_stride_eligible: bool,
    /// `true` iff loop-carried container slots preserved Perceus unique-reuse eligibility.
    pub preserves_unique_reuse: bool,
    /// Canonical [`FoldPlan`] descriptors extracted for `Merger` accumulators.
    pub fold_plans: Vec<FoldPlan>,
}

/// Summary counters for one [`super::fuse_module`] execution.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FuseStats {
    /// Outer fixpoint rounds executed.
    pub passes_run: usize,
    /// Total individual pipelines fused.
    pub fusions_applied: usize,
    /// Subset of `fusions_applied` performed by horizontal multi-consumer fusion.
    pub horizontal_fusions: usize,
    /// Total intermediate producer nodes eliminated by deforestation.
    pub deforested_intermediates: usize,
    /// Total rewrite steps emitted in `cert`.
    pub cert_steps: usize,
    /// `true` iff the pass terminated because `max_fusions` was reached.
    pub budget_exhausted: bool,
    /// Per-builder fusion counts (`[Appender, Merger, DictMerger, GroupMerger, VecMerger]`).
    pub per_builder: [u32; 5],
}

/// Output of [`super::fuse_module`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FusePassResult {
    /// Validated fused RVSDG module.
    pub module: ZirModule,
    /// Contiguous BLAKE3 certificate carrying [`zed_verify::StepJustification::Fusion`] steps.
    pub cert: VerifyCert,
    /// Detailed per-fusion plan metadata for downstream replay verifiers.
    pub plans: Vec<FusePlan>,
    /// Execution statistics and per-builder counters.
    pub stats: FuseStats,
}

/// Combined configuration for [`super::optimize_module`] (`laws` followed by `fuse`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PipelineOptConfig {
    /// 28-law algebraic rewrite configuration.
    pub laws: LawConfig,
    /// Weld builder loop fusion configuration.
    pub fuse: FuseConfig,
}

impl PipelineOptConfig {
    /// Returns a release optimization pipeline configuration.
    #[must_use]
    pub fn release() -> Self {
        Self {
            laws: LawConfig::release(),
            fuse: FuseConfig::release(),
        }
    }

    /// Returns a `--debug` (`OptLevel::Fast`) pipeline configuration.
    #[must_use]
    pub fn debug_fast() -> Self {
        Self {
            laws: LawConfig::debug_fast(),
            fuse: FuseConfig::debug_fast(),
        }
    }
}

/// Combined output of [`super::optimize_module`], unifying algebraic law and fusion
/// steps under one contiguous BLAKE3 [`VerifyCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PipelineOptResult {
    /// Validated optimized and fused RVSDG module.
    pub module: ZirModule,
    /// Unified contiguous BLAKE3 rewrite certificate accepted by `zed-verify`.
    pub cert: VerifyCert,
    /// Law application witnesses from [`crate::optimize_laws`].
    pub law_witnesses: Vec<LawWitness>,
    /// Algebraic law execution counters.
    pub law_stats: LawStats,
    /// Weld fusion plans from [`super::fuse_module`].
    pub fuse_plans: Vec<FusePlan>,
    /// Weld fusion execution counters.
    pub fuse_stats: FuseStats,
}

/// Uncompacted record produced by a single fusion inside a sweep.
pub(crate) struct PendingFusion {
    pub(crate) builder: BuilderKind,
    pub(crate) direction: FusionDirection,
    pub(crate) producers: Vec<u32>,
    pub(crate) consumers: Vec<u32>,
    pub(crate) pre_compact_theta: NodeId,
    pub(crate) deforested_intermediates: Vec<u32>,
    pub(crate) has_layout_bijection: bool,
    pub(crate) is_affine_layout: bool,
    pub(crate) linear_stride_eligible: bool,
    pub(crate) preserves_unique_reuse: bool,
    pub(crate) fold_plans: Vec<FoldPlan>,
}

pub(crate) const BUILDER_ORDER: [BuilderKind; 5] = [
    BuilderKind::Merger,
    BuilderKind::DictMerger,
    BuilderKind::GroupMerger,
    BuilderKind::VecMerger,
    BuilderKind::Appender,
];

pub(crate) const fn builder_slot(kind: BuilderKind) -> usize {
    match kind {
        BuilderKind::Appender => 0,
        BuilderKind::Merger => 1,
        BuilderKind::DictMerger => 2,
        BuilderKind::GroupMerger => 3,
        BuilderKind::VecMerger => 4,
    }
}
