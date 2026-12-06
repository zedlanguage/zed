//! Static work-stealing fork planner, cheap-first `ParBool` filter,
//! four-condition `SpeculativeSelect` admission, and bottom-up critical-path
//! DAG coarsening / HEFT-LPT scheduling (`R7-02b/par-fork-plan`,
//! `design/05-05 §3.4–§3.5`).

#![forbid(unsafe_code)]

pub mod dag_coarsen;
pub mod quantum;
pub mod spec_admit;

use thiserror::Error;
use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ForkMode, JoinMode, MAX_TRANSITIVE_REDUCE_CHUNKS, NodeId, NodeKind, ParBoolOp, RegionId,
    WorkQuantum, ZirError, ZirModule, validate_module,
};

pub use dag_coarsen::{
    CoarsenedChunk, CoarsenedDagSchedule, DagTaskGraph, DagTaskNode, coarsen_and_schedule_dag,
};
pub use quantum::{
    MIN_TAU_FORK_US, ParBoolFilterPlan, classify_fork_mode, estimate_module_region_quanta,
    filter_par_bool_cheap_first,
};
pub use spec_admit::{SpecAdmitDecision, SpecAdmitReject, SpecArmReject, admit_speculative_select};

/// Default speculative heap headroom percentage (`1..=50`, `design/05-05 §3.5`).
pub const DEFAULT_SPEC_HEADROOM_PCT: u8 = 25;

/// Hard maximum speculative heap headroom percentage (`design/05-05 §3.5`).
pub const MAX_SPEC_HEADROOM_PCT: u8 = 50;

/// Target-specific parallel-fork and speculative-branch configuration matching
/// `zed-codegen::strategy::{TargetProfile, SpeculationPolicy}` without
/// violating the Layer-4 sibling crate DAG.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ForkPlanTarget {
    /// Minimum work quantum in microseconds before spawning a parallel fork (`>= 30 us`).
    pub tau_fork_us: u32,
    /// Minimum condition work quantum for `SpeculativeSelect` (`>= tau_fork_us` when enabled).
    pub tau_spec_cond_us: u32,
    /// Minimum arm work quantum for `SpeculativeSelect` (`>= tau_fork_us` when enabled).
    pub tau_spec_arm_us: u32,
    /// Maximum speculative heap headroom percentage (`1..=50` when enabled; `0` when disabled).
    pub spec_mem_headroom_pct: u8,
    /// Maximum speculative arm count (`>= 2` when enabled; `0` when disabled).
    pub max_spec_arms: u8,
    /// `true` iff the target scheduler is `HeartbeatWorkStealing` (multicore CPU).
    pub speculation_supported: bool,
    /// Logical worker count for HEFT lane assignment (`>= 1`).
    pub worker_count: u32,
    /// Hard chunk cap for `DagSchedule` (`1..=MAX_TRANSITIVE_REDUCE_CHUNKS`).
    pub max_dag_chunks: usize,
}

impl ForkPlanTarget {
    /// Calibrated multicore `HeartbeatWorkStealing` target profile (`tau_fork = 30 us`).
    #[must_use]
    pub const fn multicore_default() -> Self {
        Self {
            tau_fork_us: MIN_TAU_FORK_US,
            tau_spec_cond_us: MIN_TAU_FORK_US,
            tau_spec_arm_us: MIN_TAU_FORK_US,
            spec_mem_headroom_pct: DEFAULT_SPEC_HEADROOM_PCT,
            max_spec_arms: 2,
            speculation_supported: true,
            worker_count: 4,
            max_dag_chunks: MAX_TRANSITIVE_REDUCE_CHUNKS,
        }
    }

    /// Serial / MCU / Wasm / GPU / HDL profile with speculation disabled.
    #[must_use]
    pub const fn serial_only() -> Self {
        Self {
            tau_fork_us: MIN_TAU_FORK_US,
            tau_spec_cond_us: 0,
            tau_spec_arm_us: 0,
            spec_mem_headroom_pct: 0,
            max_spec_arms: 0,
            speculation_supported: false,
            worker_count: 1,
            max_dag_chunks: MAX_TRANSITIVE_REDUCE_CHUNKS,
        }
    }

    /// Fail-closed validation of all normative thresholds.
    pub fn validate(&self) -> Result<(), ForkPlanError> {
        if self.tau_fork_us < MIN_TAU_FORK_US {
            return Err(ForkPlanError::InvalidTarget("tau_fork_us must be >= 30 us"));
        }
        if self.worker_count == 0 {
            return Err(ForkPlanError::InvalidTarget("worker_count must be >= 1"));
        }
        if self.max_dag_chunks == 0 || self.max_dag_chunks > MAX_TRANSITIVE_REDUCE_CHUNKS {
            return Err(ForkPlanError::InvalidTarget(
                "max_dag_chunks must lie in 1..=256",
            ));
        }
        if self.speculation_supported {
            if self.tau_spec_cond_us < self.tau_fork_us || self.tau_spec_arm_us < self.tau_fork_us {
                return Err(ForkPlanError::InvalidTarget(
                    "speculation thresholds must be >= tau_fork_us",
                ));
            }
            if self.spec_mem_headroom_pct == 0 || self.spec_mem_headroom_pct > MAX_SPEC_HEADROOM_PCT
            {
                return Err(ForkPlanError::InvalidTarget(
                    "spec_mem_headroom_pct must lie in 1..=50",
                ));
            }
            if self.max_spec_arms < 2 {
                return Err(ForkPlanError::InvalidTarget("max_spec_arms must be >= 2"));
            }
        } else if self.tau_spec_cond_us != 0
            || self.tau_spec_arm_us != 0
            || self.spec_mem_headroom_pct != 0
            || self.max_spec_arms != 0
        {
            return Err(ForkPlanError::InvalidTarget(
                "disabled speculation target must zero all speculation thresholds",
            ));
        }
        Ok(())
    }
}

/// Configuration for [`plan_module_par_forks`].
#[derive(Clone, Debug)]
pub struct ForkPlanConfig {
    /// Target parallel-fork and speculation policy.
    pub target: ForkPlanTarget,
    /// Disables `SpeculativeSelect` globally (`--no-speculate`).
    pub no_speculate: bool,
    /// Regions inside `@cryptosafe` or touching `#secret` values.
    pub cryptosafe_regions: FastHashSet<RegionId>,
    /// Nodes annotated with `@hint(speculate: #off)` or `@hint(fork: #inline)`.
    pub hint_inline_nodes: FastHashSet<NodeId>,
    /// Optional post-fusion/post-vectorization cost overrides per region.
    pub work_overrides: FastHashMap<RegionId, WorkQuantum>,
    /// Optional per-node condition work override for `Gamma` `SpeculativeSelect` sites.
    pub cond_work_overrides: FastHashMap<NodeId, WorkQuantum>,
    /// Optional hard byte cap per speculated arm (`0` = no extra static byte cap).
    pub max_spec_alloc_bytes: u64,
}

impl Default for ForkPlanConfig {
    fn default() -> Self {
        Self {
            target: ForkPlanTarget::multicore_default(),
            no_speculate: false,
            cryptosafe_regions: FastHashSet::default(),
            hint_inline_nodes: FastHashSet::default(),
            work_overrides: FastHashMap::default(),
            cond_work_overrides: FastHashMap::default(),
            max_spec_alloc_bytes: 0,
        }
    }
}

/// Typed error returned by the static parallel-fork planner.
#[derive(Debug, Error)]
pub enum ForkPlanError {
    /// Target policy thresholds failed fail-closed validation.
    #[error("invalid fork plan target configuration: {0}")]
    InvalidTarget(&'static str),
    /// Input `ZirModule` failed structural validation.
    #[error("invalid ZIR module: {0}")]
    InvalidZir(#[from] ZirError),
    /// Input DAG task graph is empty, malformed, or cyclic.
    #[error("invalid DAG task graph: {0}")]
    InvalidDagInput(&'static str),
}

/// Planned lowering decision for one candidate site in a [`ZirModule`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParForkDecision {
    /// Source node ID (`ParBool`, `Gamma`, or `ParFork`).
    pub node: NodeId,
    /// Admitted join semantics.
    pub join_mode: JoinMode,
    /// Admitted fork mode (`Inline`, `Guarded`, or `Always`).
    pub fork_mode: ForkMode,
    /// Per-arm speculative mask (`0` outside `SpeculativeSelect`).
    pub spec_arm_mask: u32,
    /// Cheap-first inline filter plan when `node` was `NodeKind::ParBool`.
    pub par_bool_filter: Option<ParBoolFilterPlan>,
    /// Rejection detail when a `Gamma` stayed sequential instead of `SpeculativeSelect`.
    pub spec_reject: Option<SpecAdmitReject>,
}

/// Aggregate planning report returned by [`plan_module_par_forks`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ForkPlanReport {
    /// Estimated post-fusion/post-vectorization work quantum per `RegionId`.
    pub region_quanta: Vec<WorkQuantum>,
    /// Per-site fork/speculation decisions in deterministic node order.
    pub decisions: Vec<ParForkDecision>,
    /// Total `ParBool` nodes analyzed.
    pub par_bool_analyzed: usize,
    /// Total cheap `ParBool` operands hoisted into inline prefixes.
    pub par_bool_inlined_operands: usize,
    /// Total `ParBool` nodes admitted to parallel cancellation (`Always`/`Guarded`).
    pub par_bool_parallel: usize,
    /// Total `Gamma` sites admitted to `JoinMode::SpeculativeSelect`.
    pub spec_select_admitted: usize,
    /// Total `Gamma` sites rejected (kept sequential).
    pub spec_select_rejected: usize,
    /// Total existing `ParFork` nodes audited.
    pub par_fork_audited: usize,
}

/// Runs post-fusion/post-vectorization static work-quantum planning, cheap-first
/// `ParBool` filtering, and four-condition `SpeculativeSelect` admission over
/// `module` in `O(V + E)` time.
pub fn plan_module_par_forks(
    module: &ZirModule,
    cfg: &ForkPlanConfig,
) -> Result<ForkPlanReport, ForkPlanError> {
    cfg.target.validate()?;
    validate_module(module)?;

    let region_quanta = estimate_module_region_quanta(module, &cfg.work_overrides);
    let mut report = ForkPlanReport {
        region_quanta,
        ..ForkPlanReport::default()
    };

    for (nid, node) in module.nodes.iter_enumerated() {
        let in_crypto = cfg.cryptosafe_regions.contains(&node.region);
        match node.kind {
            NodeKind::ParBool {
                op,
                full_scan,
                branches,
            } => plan_par_bool_site(
                module,
                nid,
                (op, full_scan, branches),
                cfg,
                in_crypto,
                &mut report,
            ),
            NodeKind::Gamma { branches } => {
                plan_gamma_spec_site(module, nid, branches, cfg, in_crypto, &mut report);
            }
            NodeKind::ParFork {
                join_mode,
                spec_arm_mask,
                branches,
                ..
            } => {
                let br_quanta = collect_quanta(
                    module.par_fork_branches(branches).unwrap_or(&[]),
                    &report.region_quanta,
                );
                let fork_mode = if cfg.hint_inline_nodes.contains(&nid) {
                    ForkMode::Inline
                } else {
                    classify_fork_mode(&br_quanta, cfg.target.tau_fork_us, in_crypto)
                };
                report.par_fork_audited += 1;
                report.decisions.push(ParForkDecision {
                    node: nid,
                    join_mode,
                    fork_mode,
                    spec_arm_mask,
                    par_bool_filter: None,
                    spec_reject: None,
                });
            }
            _ => {}
        }
    }
    Ok(report)
}

fn plan_par_bool_site(
    module: &ZirModule,
    nid: NodeId,
    spec: (ParBoolOp, bool, zed_zir::IdSpan),
    cfg: &ForkPlanConfig,
    in_crypto: bool,
    report: &mut ForkPlanReport,
) {
    let (op, full_scan, branches) = spec;
    let brs = module.par_bool_branches(branches).unwrap_or(&[]);
    let br_quanta = collect_quanta(brs, &report.region_quanta);
    let force_inline = cfg.hint_inline_nodes.contains(&nid);
    let filter = filter_par_bool_cheap_first(
        &br_quanta,
        cfg.target.tau_fork_us,
        full_scan || force_inline,
        in_crypto,
    );
    report.par_bool_analyzed += 1;
    report.par_bool_inlined_operands += filter.inline_prefix.len();
    if !matches!(filter.fork_mode, ForkMode::Inline) {
        report.par_bool_parallel += 1;
    }
    let join_mode = match op {
        ParBoolOp::And => JoinMode::CancelOnFalse,
        ParBoolOp::Or => JoinMode::CancelOnTrue,
    };
    let fork_mode = filter.fork_mode;
    report.decisions.push(ParForkDecision {
        node: nid,
        join_mode,
        fork_mode,
        spec_arm_mask: 0,
        par_bool_filter: Some(filter),
        spec_reject: None,
    });
}

fn plan_gamma_spec_site(
    module: &ZirModule,
    nid: NodeId,
    branches: zed_zir::IdSpan,
    cfg: &ForkPlanConfig,
    in_crypto: bool,
    report: &mut ForkPlanReport,
) {
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    let arm_quanta = collect_quanta(brs, &report.region_quanta);
    let cond_q = cfg
        .cond_work_overrides
        .get(&nid)
        .copied()
        .unwrap_or_else(|| estimate_cond_quantum(module, nid, &report.region_quanta));
    match admit_speculative_select(module, nid, cond_q, brs, &arm_quanta, cfg, in_crypto) {
        Ok(dec) => {
            report.spec_select_admitted += 1;
            report.decisions.push(ParForkDecision {
                node: nid,
                join_mode: JoinMode::SpeculativeSelect,
                fork_mode: dec.fork_mode,
                spec_arm_mask: dec.spec_arm_mask,
                par_bool_filter: None,
                spec_reject: None,
            });
        }
        Err(reason) => {
            report.spec_select_rejected += 1;
            report.decisions.push(ParForkDecision {
                node: nid,
                join_mode: JoinMode::SpeculativeSelect,
                fork_mode: ForkMode::Inline,
                spec_arm_mask: 0,
                par_bool_filter: None,
                spec_reject: Some(reason),
            });
        }
    }
}

fn estimate_cond_quantum(
    module: &ZirModule,
    gamma_nid: NodeId,
    region_quanta: &[WorkQuantum],
) -> WorkQuantum {
    let Some(&cond_val) = module.node_inputs(gamma_nid).and_then(|ins| ins.first()) else {
        return WorkQuantum::ZERO;
    };
    let Some(def) = module.values.get(cond_val) else {
        return WorkQuantum::ZERO;
    };
    let zed_zir::ValueOrigin::NodeOutput { node: prod, .. } = def.origin else {
        return WorkQuantum::ZERO;
    };
    let Some(pnode) = module.nodes.get(prod) else {
        return WorkQuantum::ZERO;
    };
    match pnode.kind {
        NodeKind::Apply {
            target: zed_zir::ApplyTarget::Direct(fid),
        } => module
            .funcs
            .get(fid)
            .and_then(|f| region_quanta.get(f.body.index()).copied())
            .unwrap_or(quantum::DEFAULT_CALL_QUANTUM),
        NodeKind::Theta { body } => {
            let bq = region_quanta
                .get(body.index())
                .copied()
                .unwrap_or(WorkQuantum::ZERO);
            WorkQuantum {
                work_lb_us: bq.work_lb_us,
                work_ub_us: bq.work_ub_us.saturating_mul(64).max(MIN_TAU_FORK_US),
                depth_ub_us: bq.depth_ub_us.saturating_mul(64).max(MIN_TAU_FORK_US),
                alloc_bytes_ub: bq.alloc_bytes_ub.saturating_mul(64),
                super_constant: true,
            }
        }
        _ => WorkQuantum::constant(1, 2, 0),
    }
}

fn collect_quanta(regions: &[RegionId], region_quanta: &[WorkQuantum]) -> Vec<WorkQuantum> {
    regions
        .iter()
        .map(|&r| {
            region_quanta
                .get(r.index())
                .copied()
                .unwrap_or(WorkQuantum::ZERO)
        })
        .collect()
}
