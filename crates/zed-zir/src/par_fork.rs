//! Structured parallel fork-join, speculative branch select (`NodeKind::ParFork`),
//! and coarsened static partial-order chunk schedule (`NodeKind::DagSchedule`)
//! ZIR metadata and builder helpers (`R7-02b/par-fork-plan`, `design/05-05 §3.5`).

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::builder::ModuleBuilder;
use crate::error::ZirError;
use crate::facts::EdgeFact;
use crate::ir::{IdSpan, NodeId, NodeKind, RegionId, ValueId, ZirModule, checked_u32};

/// Join semantics for [`NodeKind::ParFork`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum JoinMode {
    /// Mandatory independent operands/calls/constructors returning all `k` branch results.
    All = 0,
    /// Temporal short-circuit parallel conjunction (`&&&`) cancelling siblings on `false`.
    CancelOnFalse = 1,
    /// Temporal short-circuit parallel disjunction (`|||`) cancelling siblings on `true`.
    CancelOnTrue = 2,
    /// Condition-plus-speculative-arms lowering for eligible `if` / bounded `match`.
    SpeculativeSelect = 3,
}

impl JoinMode {
    /// Binary wire tag (`0..=3`).
    #[inline]
    #[must_use]
    pub const fn to_tag(self) -> u8 {
        self as u8
    }

    /// Decodes a binary wire tag (`0..=3`).
    #[inline]
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::All),
            1 => Some(Self::CancelOnFalse),
            2 => Some(Self::CancelOnTrue),
            3 => Some(Self::SpeculativeSelect),
            _ => None,
        }
    }

    /// Canonical S-expression token.
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::All => "all",
            Self::CancelOnFalse => "cancel-on-false",
            Self::CancelOnTrue => "cancel-on-true",
            Self::SpeculativeSelect => "speculative-select",
        }
    }

    /// Parses a canonical S-expression token.
    #[inline]
    #[must_use]
    pub fn from_text(tok: &str) -> Option<Self> {
        match tok {
            "all" => Some(Self::All),
            "cancel-on-false" => Some(Self::CancelOnFalse),
            "cancel-on-true" => Some(Self::CancelOnTrue),
            "speculative-select" => Some(Self::SpeculativeSelect),
            _ => None,
        }
    }
}

/// Static fork-point admission mode (`design/05-05 §3.5(1)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ForkMode {
    /// At least two independent chunks satisfy `W_lb >= tau_fork`.
    Always = 0,
    /// Dynamic super-constant work guarded by an `O(1)` runtime predicate at `inputs[0]`.
    Guarded = 1,
    /// Below fork quantum: executes strictly inline with zero `CancelGroup` and non-atomic RC.
    Inline = 2,
}

impl ForkMode {
    /// Returns `true` iff this node may spawn concurrent work (`Always` or `Guarded`).
    #[inline]
    #[must_use]
    pub const fn is_parallel(self) -> bool {
        !matches!(self, Self::Inline)
    }

    /// Binary wire tag (`0..=2`).
    #[inline]
    #[must_use]
    pub const fn to_tag(self) -> u8 {
        self as u8
    }

    /// Decodes a binary wire tag (`0..=2`).
    #[inline]
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Always),
            1 => Some(Self::Guarded),
            2 => Some(Self::Inline),
            _ => None,
        }
    }

    /// Canonical S-expression token.
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Always => "always",
            Self::Guarded => "guarded",
            Self::Inline => "inline",
        }
    }

    /// Parses a canonical S-expression token.
    #[inline]
    #[must_use]
    pub fn from_text(tok: &str) -> Option<Self> {
        match tok {
            "always" => Some(Self::Always),
            "guarded" => Some(Self::Guarded),
            "inline" => Some(Self::Inline),
            _ => None,
        }
    }
}

/// Calibrated post-fusion/post-vectorization work-quantum summary for one branch or DAG chunk.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct WorkQuantum {
    /// Proved lower-bound CPU work in microseconds.
    pub work_lb_us: u32,
    /// Proved upper-bound CPU work in microseconds (`work_ub_us >= work_lb_us`).
    pub work_ub_us: u32,
    /// Critical-path span upper bound in microseconds.
    pub depth_ub_us: u32,
    /// Heap allocation upper bound in bytes (`0` for allocation-free regions).
    pub alloc_bytes_ub: u64,
    /// `true` iff symbolic work grows super-constantly with runtime input sizes.
    pub super_constant: bool,
}

impl WorkQuantum {
    /// Zero work and zero allocation quantum.
    pub const ZERO: Self = Self {
        work_lb_us: 0,
        work_ub_us: 0,
        depth_ub_us: 0,
        alloc_bytes_ub: 0,
        super_constant: false,
    };

    /// Creates a calibrated work quantum with `work_ub_us >= work_lb_us`.
    #[inline]
    #[must_use]
    pub const fn new(
        work_lb_us: u32,
        work_ub_us: u32,
        depth_ub_us: u32,
        alloc_bytes_ub: u64,
        super_constant: bool,
    ) -> Self {
        Self {
            work_lb_us,
            work_ub_us,
            depth_ub_us,
            alloc_bytes_ub,
            super_constant,
        }
    }

    /// Constructs a constant-time (`!super_constant`) quantum with `lb <= ub`.
    #[inline]
    #[must_use]
    pub const fn constant(work_lb_us: u32, work_ub_us: u32, alloc_bytes_ub: u64) -> Self {
        let ub = if work_ub_us < work_lb_us {
            work_lb_us
        } else {
            work_ub_us
        };
        Self {
            work_lb_us,
            work_ub_us: ub,
            depth_ub_us: ub,
            alloc_bytes_ub,
            super_constant: false,
        }
    }

    /// Saturating sequential composition of two work quanta.
    #[inline]
    #[must_use]
    pub const fn saturating_add(self, rhs: Self) -> Self {
        Self {
            work_lb_us: self.work_lb_us.saturating_add(rhs.work_lb_us),
            work_ub_us: self.work_ub_us.saturating_add(rhs.work_ub_us),
            depth_ub_us: self.depth_ub_us.saturating_add(rhs.depth_ub_us),
            alloc_bytes_ub: self.alloc_bytes_ub.saturating_add(rhs.alloc_bytes_ub),
            super_constant: self.super_constant || rhs.super_constant,
        }
    }
}

/// Attached per-node work-quantum and policy metadata for one [`NodeKind::ParFork`] node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParForkPlan {
    /// Target [`NodeKind::ParFork`] node handle.
    pub node: NodeId,
    /// Per-branch calibrated work quanta (`len == branches.len()`).
    pub branch_quanta: Vec<WorkQuantum>,
    /// Optional runtime `ForkGuard` predicate (`Some(inputs[0])` iff `ForkMode::Guarded`).
    pub guard: Option<ValueId>,
    /// Speculative heap headroom percentage (`0` unless `SpeculativeSelect`, else `1..=50`).
    pub spec_mem_headroom_pct: u8,
    /// `true` iff this fork sits inside a `@cryptosafe` or secret-bearing scope.
    pub cryptosafe: bool,
}

/// Input binding source for one parameter of a coarsened [`NodeKind::DagSchedule`] chunk.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DagInputSource {
    /// Forwarded outer input `inputs[index]` (excluding `ForkGuard` at `0` when `Guarded`).
    OuterInput(u32),
    /// Output `result_idx` produced by predecessor chunk `chunk`.
    ChunkOutput {
        /// Zero-based predecessor chunk index (`chunk < consumer_chunk` in topo order).
        chunk: u32,
        /// Zero-based result index inside the predecessor chunk's `Region::results`.
        result_idx: u32,
    },
}

/// Metadata for one coarsened sub-DAG chunk in a [`DagSchedulePlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagChunkMeta {
    /// Chunk body region (`RegionKind::DagChunk`).
    pub region: RegionId,
    /// Calibrated chunk work quantum (`>= tau_fork` for nontrivial parallel chunks).
    pub quantum: WorkQuantum,
    /// Deterministic static HEFT upward priority rank.
    pub heft_rank: u64,
    /// Deterministic static LPT (longest processing time) priority rank.
    pub lpt_rank: u64,
    /// Static HEFT target worker lane hint.
    pub heft_lane: u32,
    /// Exact ordered sources feeding `region.params[0..params.len()]`.
    pub input_sources: Vec<DagInputSource>,
    /// Expected number of results produced by `region.results`.
    pub result_count: u32,
}

/// Explicit readiness edge `from_chunk -> to_chunk` in a transitive-reduced chunk DAG.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DagChunkEdge {
    /// Producer / prerequisite chunk index.
    pub from_chunk: u32,
    /// Dependent / successor chunk index.
    pub to_chunk: u32,
}

/// Attached statically carved, transitive-reduced partial-order schedule for [`NodeKind::DagSchedule`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagSchedulePlan {
    /// Target [`NodeKind::DagSchedule`] node handle.
    pub node: NodeId,
    /// Static fork admission mode (`Always`, `Guarded`, or `Inline`).
    pub fork_mode: ForkMode,
    /// Coarsened chunk descriptors (`len >= 2`, `1:1` with `chunks` span).
    pub chunks: Vec<DagChunkMeta>,
    /// Strictly acyclic, strictly transitive-reduced inter-chunk readiness edges.
    pub edges: Vec<DagChunkEdge>,
    /// Mapping from each `DagSchedule` node output to `(chunk_idx, result_idx)`.
    pub output_sources: Vec<(u32, u32)>,
}

/// Builder specification for [`ModuleBuilder::emit_par_fork`].
#[derive(Clone, Debug)]
pub struct ParForkEmitSpec<'a> {
    /// Join semantics (`All`, `CancelOnFalse`, `CancelOnTrue`, `SpeculativeSelect`).
    pub join_mode: JoinMode,
    /// Static fork mode (`Always`, `Guarded`, `Inline`).
    pub fork_mode: ForkMode,
    /// Optional 32-bit speculative arm bitmask (non-zero only for `SpeculativeSelect`).
    pub spec_arm_mask: u32,
    /// Optional runtime `ForkGuard` value (`Some(v)` iff `fork_mode == ForkMode::Guarded`).
    pub guard: Option<ValueId>,
    /// Forwarded outer values passed to every branch region.
    pub forwarded_inputs: &'a [ValueId],
    /// Branch regions (`len >= 2`; for `SpeculativeSelect`, `branches[0]` is cond and `branches[1..]` are arms).
    pub branches: &'a [RegionId],
    /// Per-branch calibrated work quanta (`len == branches.len()`).
    pub branch_quanta: Vec<WorkQuantum>,
    /// Output edge facts (`len == branches.len()` for `All`; `1` otherwise).
    pub out_facts: &'a [EdgeFact],
    /// Speculative heap headroom percentage (`0` unless `SpeculativeSelect`).
    pub spec_mem_headroom_pct: u8,
    /// Whether this site sits inside `@cryptosafe` / secret scope.
    pub cryptosafe: bool,
}

/// Builder specification for [`ModuleBuilder::emit_dag_schedule`].
#[derive(Clone, Debug)]
pub struct DagScheduleEmitSpec<'a> {
    /// Static fork admission mode (`Always`, `Guarded`, `Inline`).
    pub fork_mode: ForkMode,
    /// Optional runtime `ForkGuard` value (`Some(v)` iff `fork_mode == ForkMode::Guarded`).
    pub guard: Option<ValueId>,
    /// Outer inputs referenced by [`DagInputSource::OuterInput`].
    pub outer_inputs: &'a [ValueId],
    /// Coarsened chunk descriptors (`len >= 2`).
    pub chunks: Vec<DagChunkMeta>,
    /// Transitive-reduced acyclic readiness edges.
    pub edges: Vec<DagChunkEdge>,
    /// Mapping from node outputs to `(chunk_idx, result_idx)`.
    pub output_sources: Vec<(u32, u32)>,
    /// Output edge facts (`len == output_sources.len()`).
    pub out_facts: &'a [EdgeFact],
}

impl ZirModule {
    /// Returns the bounds-checked slice of branch [`RegionId`]s for [`NodeKind::ParFork`].
    #[must_use]
    pub fn par_fork_branches(&self, branches: IdSpan) -> Option<&[RegionId]> {
        let range = branches.checked_range(self.region_pool.len())?;
        self.region_pool.get(range)
    }

    /// Returns the bounds-checked slice of chunk [`RegionId`]s for [`NodeKind::DagSchedule`].
    #[must_use]
    pub fn dag_schedule_chunks(&self, chunks: IdSpan) -> Option<&[RegionId]> {
        let range = chunks.checked_range(self.region_pool.len())?;
        self.region_pool.get(range)
    }

    /// Returns the attached [`ParForkPlan`] for `node`, if present.
    #[must_use]
    pub fn par_fork_plan_for(&self, node: NodeId) -> Option<&ParForkPlan> {
        self.par_fork_plans.iter().find(|p| p.node == node)
    }

    /// Returns the attached [`DagSchedulePlan`] at `schedule_idx`, if in bounds.
    #[must_use]
    pub fn dag_schedule_plan(&self, schedule_idx: u32) -> Option<&DagSchedulePlan> {
        self.dag_schedules.get(schedule_idx as usize)
    }
}

impl ModuleBuilder {
    /// Emits a [`NodeKind::ParFork`] node together with its attached [`ParForkPlan`].
    pub fn emit_par_fork(
        &mut self,
        region: RegionId,
        spec: ParForkEmitSpec<'_>,
        span: Span,
    ) -> Result<(NodeId, Vec<ValueId>), ZirError> {
        let mut all_inputs =
            Vec::with_capacity(spec.forwarded_inputs.len() + usize::from(spec.guard.is_some()));
        if let Some(g) = spec.guard {
            all_inputs.push(g);
        }
        all_inputs.extend_from_slice(spec.forwarded_inputs);

        let m = self.module_mut();
        let start = checked_u32(m.region_pool.len(), "region_pool")?;
        let len = checked_u32(spec.branches.len(), "region_pool")?;
        m.region_pool.extend_from_slice(spec.branches);
        let kind = NodeKind::ParFork {
            join_mode: spec.join_mode,
            fork_mode: spec.fork_mode,
            spec_arm_mask: spec.spec_arm_mask,
            branches: IdSpan::new(start, len),
        };
        let (nid, outs) = self.emit_node(region, kind, &all_inputs, spec.out_facts, span)?;
        self.module_mut().par_fork_plans.push(ParForkPlan {
            node: nid,
            branch_quanta: spec.branch_quanta,
            guard: spec.guard,
            spec_mem_headroom_pct: spec.spec_mem_headroom_pct,
            cryptosafe: spec.cryptosafe,
        });
        Ok((nid, outs))
    }

    /// Emits a [`NodeKind::DagSchedule`] node together with its attached [`DagSchedulePlan`].
    pub fn emit_dag_schedule(
        &mut self,
        region: RegionId,
        spec: DagScheduleEmitSpec<'_>,
        span: Span,
    ) -> Result<(NodeId, Vec<ValueId>), ZirError> {
        let mut all_inputs =
            Vec::with_capacity(spec.outer_inputs.len() + usize::from(spec.guard.is_some()));
        if let Some(g) = spec.guard {
            all_inputs.push(g);
        }
        all_inputs.extend_from_slice(spec.outer_inputs);

        let chunk_regions: Vec<RegionId> = spec.chunks.iter().map(|c| c.region).collect();
        let m = self.module_mut();
        let start = checked_u32(m.region_pool.len(), "region_pool")?;
        let len = checked_u32(chunk_regions.len(), "region_pool")?;
        m.region_pool.extend_from_slice(&chunk_regions);
        let schedule_idx = checked_u32(m.dag_schedules.len(), "dag_schedules")?;
        let kind = NodeKind::DagSchedule {
            fork_mode: spec.fork_mode,
            chunks: IdSpan::new(start, len),
            schedule_idx,
        };
        let (nid, outs) = self.emit_node(region, kind, &all_inputs, spec.out_facts, span)?;
        self.module_mut().dag_schedules.push(DagSchedulePlan {
            node: nid,
            fork_mode: spec.fork_mode,
            chunks: spec.chunks,
            edges: spec.edges,
            output_sources: spec.output_sources,
        });
        Ok((nid, outs))
    }
}
