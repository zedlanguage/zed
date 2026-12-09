//! Driver middle end: runs zed-opt's certified optimizer over the post-PE
//! residual ZIR of every compiled unit before code generation.
//!
//! Order: `validate_module` → `optimize_module` (algebraic laws, then Weld
//! fusion, each followed by compaction) → `validate_module` on the result →
//! strict `verify_combined_cert` replay (`Grade::Proved` required) → refcount
//! re-planning and balance check → fold-plan extraction → per-function e-graph
//! saturation and cost extraction with independent certificate replay. Any
//! failure fails the compile closed; the residual module is replaced only
//! after every check has passed.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::egraph::zir_bridge::{
    ZirBridgeError, ZirConvergeConfig, converge_zir_func, splice_extracted_funcs_into_module,
};
use zed_opt::egraph::{EGraphError, ExtractedDag, ExtractedNode};
use zed_opt::{
    Determinism, OptError, PipelineOptConfig, PipelineOptResult, extract_fold_plans,
    optimize_module,
};
use zed_stage::{StageLimits, StagedUnit};
use zed_verify::egraph_verify::{EGraphCert, VerifyPolicy, verify_egraph_cert};
use zed_zir::{AliasClass, FuncId, ModuleRcPlan, ZirModule, validate_module};

use crate::DriverError;
use crate::oracle_opt::{check_r3_opt_audit, ensure_proved_grade, plan_and_verify_opt_rc};

/// Configuration for [`crate::compile_source`].
#[derive(Clone, Copy, Debug)]
pub struct CompileConfig {
    /// Staging work and memory bounds (`W = 10^8`, `M = 64 MiB` by default).
    pub stage_limits: StageLimits,
    /// Automatically links referenced exports from the embedded standard prelude (`true` by default).
    pub use_prelude: bool,
    /// Middle-end optimization level applied to the residual module (`Release` by default).
    pub middle_end: MiddleEndLevel,
}

impl Default for CompileConfig {
    fn default() -> Self {
        Self::at(MiddleEndLevel::Release)
    }
}

impl CompileConfig {
    /// Default limits and prelude linking with the middle end at `level`.
    #[must_use]
    pub fn at(middle_end: MiddleEndLevel) -> Self {
        Self {
            stage_limits: StageLimits::default(),
            use_prelude: true,
            middle_end,
        }
    }
}

/// Optimization level of the driver middle end.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum MiddleEndLevel {
    /// Skip the middle end; codegen sees the unoptimized residual module.
    Off,
    /// Location-preserving laws only, fusion and e-graph suppressed (`--debug`).
    Debug,
    /// Full law catalog, fusion, fold plans, and e-graph extraction.
    #[default]
    Release,
}

/// Counters describing one middle-end run over a compiled unit.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MiddleEndReport {
    /// Level the middle end ran at.
    pub level: MiddleEndLevel,
    /// Reason the optimizer was not run, when it was skipped.
    pub skipped: Option<&'static str>,
    /// Whether the residual module was replaced by the optimized module.
    pub applied: bool,
    /// Algebraic-law rewrites applied.
    pub law_rewrites: usize,
    /// Weld fusions applied.
    pub fusions: usize,
    /// Intermediate collections removed by fusion.
    pub deforested: usize,
    /// Steps in the combined certificate replayed by `zed-verify`.
    pub cert_steps: usize,
    /// Fold plans extracted from the optimized module.
    pub fold_plans: usize,
    /// Functions saturated and extracted through the e-graph.
    pub egraph_funcs: usize,
    /// E-graph rule merges across all saturated functions.
    pub egraph_merges: usize,
    /// Node count of the residual module before optimization.
    pub nodes_before: usize,
    /// Node count of the residual module after optimization.
    pub nodes_after: usize,
}

impl MiddleEndReport {
    /// Total law rewrites plus fusions applied to the module.
    #[must_use]
    pub const fn rewrites(&self) -> usize {
        self.law_rewrites + self.fusions
    }
}

impl std::fmt::Display for MiddleEndReport {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "middle-end: level={:?} applied={} law_rewrites={} fusions={} deforested={} \
             cert_steps={} fold_plans={} egraph_funcs={} egraph_merges={} nodes={}->{}",
            self.level,
            self.applied,
            self.law_rewrites,
            self.fusions,
            self.deforested,
            self.cert_steps,
            self.fold_plans,
            self.egraph_funcs,
            self.egraph_merges,
            self.nodes_before,
            self.nodes_after,
        )?;
        match self.skipped {
            Some(reason) => write!(f, " skipped={reason}"),
            None => Ok(()),
        }
    }
}

/// Returns the name of the first module table that compaction does not carry
/// across, or `None` when the module is safe to optimize.
#[must_use]
pub fn unsupported_table(m: &ZirModule) -> Option<&'static str> {
    let tables = [
        (m.ddg_ranks.is_empty(), "ddg_ranks"),
        (m.theta_plans.is_empty(), "theta_plans"),
        (m.frame_plans.is_empty(), "frame_plans"),
        (m.patch_plans.is_empty(), "patch_plans"),
        (m.splice_plans.is_empty(), "splice_plans"),
        (m.stream_plans.is_empty(), "stream_plans"),
        (m.dag_schedules.is_empty(), "dag_schedules"),
        (m.intrinsics.is_empty(), "intrinsics"),
        (m.cryptosafe_funcs.is_empty(), "cryptosafe_funcs"),
        (m.cpu_tiers.is_empty(), "cpu_tiers"),
        (m.tier_variants.is_empty(), "tier_variants"),
    ];
    tables
        .iter()
        .find(|(empty, _)| !empty)
        .map(|&(_, name)| name)
}

/// Optimized residual module paired with its re-planned, balanced refcount plan.
pub type OptimizedModule = (ZirModule, ModuleRcPlan);

/// Module optimizer run by the middle end ([`optimize_module`] in production).
pub(crate) type Optimizer =
    fn(&ZirModule, &Interner, &PipelineOptConfig) -> Result<PipelineOptResult, OptError>;

/// Runs the middle end at `level` over `staged`'s residual module in place.
///
/// # Errors
/// See [`optimize_residual`].
pub fn run_middle_end(
    staged: &mut StagedUnit,
    interner: &Interner,
    level: MiddleEndLevel,
) -> Result<MiddleEndReport, DriverError> {
    let Some(res) = staged.residual.as_mut() else {
        return Ok(MiddleEndReport {
            level,
            skipped: Some("no residual module"),
            ..MiddleEndReport::default()
        });
    };
    let (optimized, report) = optimize_residual(&res.residual_module, interner, level)?;
    if let Some((module, rc)) = optimized {
        res.residual_module = module;
        res.residual_rc_plan = rc;
    }
    Ok(report)
}

/// Optimizes `module` at `level` and checks the result; returns the new
/// module and refcount plan, or `None` when the level or module tables
/// require leaving `module` unchanged.
///
/// # Errors
/// Returns [`DriverError`] when the module is invalid before or after
/// optimization, the certificate does not replay to `Grade::Proved`, the
/// refcount plan does not balance, or an e-graph certificate is rejected.
pub fn optimize_residual(
    module: &ZirModule,
    interner: &Interner,
    level: MiddleEndLevel,
) -> Result<(Option<OptimizedModule>, MiddleEndReport), DriverError> {
    optimize_residual_with(module, interner, level, optimize_module)
}

/// [`optimize_residual`] with an explicit `optimizer`; every check after the
/// optimizer runs unchanged, so a faulty optimizer fails closed.
pub(crate) fn optimize_residual_with(
    module: &ZirModule,
    interner: &Interner,
    level: MiddleEndLevel,
    optimizer: Optimizer,
) -> Result<(Option<OptimizedModule>, MiddleEndReport), DriverError> {
    let mut report = MiddleEndReport {
        level,
        nodes_before: module.nodes.len(),
        nodes_after: module.nodes.len(),
        ..MiddleEndReport::default()
    };
    let cfg = match level {
        MiddleEndLevel::Off => {
            report.skipped = Some("disabled");
            return Ok((None, report));
        }
        MiddleEndLevel::Debug => PipelineOptConfig::debug_fast(),
        MiddleEndLevel::Release => PipelineOptConfig::release(),
    };
    if let Some(table) = unsupported_table(module) {
        report.skipped = Some(table);
        return Ok((None, report));
    }
    let (mut opt, mut rc) = optimize_and_check(module, interner, &cfg, optimizer, &mut report)?;
    if level == MiddleEndLevel::Release {
        report.fold_plans = extract_fold_plans(&opt, Determinism::BitIdentical)?.len();
        let eg = egraph_pass(&opt, interner, &ZirConvergeConfig::default())?;
        report.egraph_funcs = eg.funcs;
        report.egraph_merges = eg.merges;
        if let Some(mut spliced) = eg.module {
            validate_module(&spliced).map_err(OptError::from)?;
            rc = plan_and_verify_opt_rc(&mut spliced)?;
            opt = spliced;
        }
    }
    report.nodes_after = opt.nodes.len();
    report.applied = true;
    Ok((Some((opt, rc)), report))
}

fn optimize_and_check(
    before: &ZirModule,
    interner: &Interner,
    cfg: &PipelineOptConfig,
    optimizer: Optimizer,
    report: &mut MiddleEndReport,
) -> Result<OptimizedModule, DriverError> {
    let before = &untrusted_unique(before);
    validate_module(before).map_err(OptError::from)?;
    let out = optimizer(before, interner, cfg)?;
    report.law_rewrites = out.law_stats.rewrites_applied;
    report.fusions = out.fuse_stats.fusions_applied;
    report.deforested = out.fuse_stats.deforested_intermediates;
    report.cert_steps = out.cert.steps.len();
    let mut opt = out.module;
    validate_module(&opt).map_err(OptError::from)?;
    check_r3_opt_audit(before, &opt, &out.cert, interner, true)?;
    let rc = plan_and_verify_opt_rc(&mut opt)?;
    Ok((opt, rc))
}

/// Copy of `module` with every input `AliasClass::Unique` edge fact reset to
/// `Unknown`. The refcount planner never trusts input `Unique` either; the
/// re-planning step writes back `Unique` only where it proves exclusive
/// ownership, so laws gated on `Unique` never act on an unproved claim.
fn untrusted_unique(module: &ZirModule) -> ZirModule {
    let mut out = module.clone();
    for fact in &mut out.edge_facts {
        if fact.alias == AliasClass::Unique {
            fact.alias = AliasClass::Unknown;
        }
    }
    out
}

/// Result of running [`egraph_pass`] across all pure scalar functions in a module.
#[derive(Clone, Debug)]
pub struct EGraphPassOutput {
    /// Number of functions saturated and verified through the e-graph.
    pub funcs: usize,
    /// Total rule merges applied across all saturated functions.
    pub merges: usize,
    /// Number of functions whose bodies were replaced in the returned module.
    pub replaced_funcs: usize,
    /// Spliced and compacted module when at least one function body changed.
    pub module: Option<ZirModule>,
}

/// Returns `true` strictly for explicitly non-fatal e-graph skip reasons
/// (unsupported ZIR ops/types/regions, non-single-result functions, or arena
/// budget caps). Proof-emission, extraction, reconstruction, and integrity
/// errors ALWAYS return `false` so callers fail closed.
const fn is_skippable_egraph_err(err: &ZirBridgeError) -> bool {
    match err {
        ZirBridgeError::InvalidFunction { .. } | ZirBridgeError::UnsupportedNode { .. } => true,
        ZirBridgeError::EGraph(
            EGraphError::NodeLimitExceeded { .. }
            | EGraphError::ClassLimitExceeded { .. }
            | EGraphError::RebuildLimitExceeded { .. }
            | EGraphError::AcArityLimitExceeded { .. },
        ) => true,
        ZirBridgeError::EGraph(
            EGraphError::InvalidLimits { .. }
            | EGraphError::InvalidClassId { .. }
            | EGraphError::InvalidNodeId { .. }
            | EGraphError::SecretInvariantViolation { .. }
            | EGraphError::UnionFindCapacity(_),
        )
        | ZirBridgeError::Ematch(_)
        | ZirBridgeError::Saturation(_)
        | ZirBridgeError::Extract(_)
        | ZirBridgeError::CertEmit(_)
        | ZirBridgeError::Reconstruct { .. }
        | ZirBridgeError::Zir(_) => false,
    }
}

/// Saturates every pure scalar function of `module` through the e-graph,
/// extracts the cheapest acyclic term, replays its proof certificate under
/// `VerifyPolicy::strict_default()`, and splices verified improvements back
/// into a compacted [`ZirModule`].
///
/// Functions outside the bridge's pure total scalar subset or exceeding the
/// e-graph arena budget in `cfg` are skipped cleanly. Proof-emission,
/// extraction, reconstruction, and certificate-integrity failures fail closed.
///
/// # Errors
/// Returns [`DriverError`] on any non-skippable bridge error or when a
/// converged function's certificate does not replay to `Grade::Proved`.
pub fn egraph_pass(
    module: &ZirModule,
    interner: &Interner,
    cfg: &ZirConvergeConfig,
) -> Result<EGraphPassOutput, DriverError> {
    let (mut funcs, mut merges) = (0usize, 0usize);
    let mut replacements: Vec<(FuncId, ExtractedDag)> = Vec::new();
    for idx in 0..module.funcs.len() {
        let fid = FuncId(u32::try_from(idx).unwrap_or(u32::MAX));
        let conv = match converge_zir_func(module, fid, cfg, interner) {
            Ok(c) => c,
            Err(err) if is_skippable_egraph_err(&err) => continue,
            Err(err) => return Err(egraph_err(&err)),
        };
        check_egraph_cert(&conv.cert)?;
        funcs += 1;
        merges += conv.saturation.rule_merges;
        let orig_nodes = module
            .funcs
            .get(fid)
            .and_then(|f| module.regions.get(f.body))
            .map_or(0, |r| r.nodes.len());
        let extracted_ops = conv
            .extracted
            .nodes
            .iter()
            .filter(|n| !matches!(n, ExtractedNode::Var(_)))
            .count();
        if conv.saturation.total_merges > 0 || extracted_ops < orig_nodes {
            replacements.push((fid, conv.extracted));
        }
    }
    let replaced_funcs = replacements.len();
    let spliced = if replacements.is_empty() {
        None
    } else {
        let refs: Vec<(FuncId, &ExtractedDag)> =
            replacements.iter().map(|(fid, dag)| (*fid, dag)).collect();
        match splice_extracted_funcs_into_module(module, &refs, interner) {
            Ok(m) => Some(m),
            Err(e) => return Err(egraph_err(&e)),
        }
    };
    Ok(EGraphPassOutput {
        funcs,
        merges,
        replaced_funcs,
        module: spliced,
    })
}

/// Replays `cert` under the strict default policy and requires `Grade::Proved`.
///
/// # Errors
/// Returns [`DriverError`] when replay rejects `cert` or grades it below `Proved`.
pub fn check_egraph_cert(cert: &EGraphCert) -> Result<(), DriverError> {
    let policy = VerifyPolicy::strict_default();
    let report = verify_egraph_cert(cert, &policy).map_err(|err| egraph_err(&err))?;
    ensure_proved_grade(report.grade)
}

fn egraph_err(err: &dyn std::fmt::Display) -> DriverError {
    DriverError::Runtime(format!("e-graph pass failed: {err}"))
}

#[cfg(test)]
#[path = "middle_end_tests.rs"]
mod tests;
