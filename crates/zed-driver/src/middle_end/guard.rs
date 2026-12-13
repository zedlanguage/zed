//! Module table compatibility guards and certified optimize-and-check helper
//! for [`super`].

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::{OptError, PipelineOptConfig};
use zed_zir::{AliasClass, ZirModule, validate_module};

use super::{MiddleEndReport, OptimizedModule, Optimizer};
use crate::DriverError;
use crate::oracle_opt::{check_r3_opt_audit, plan_and_verify_opt_rc};

/// Returns the name of the first module table that compaction does not carry
/// across, or `None` when the module is safe to optimize.
///
/// `cryptosafe_funcs` takes independent precedence over every other table: a
/// `@cryptosafe` module always selects the protected constant-time fast path,
/// whatever DDG, schedule, intrinsic, or tier metadata it also carries.
#[must_use]
pub fn unsupported_table(m: &ZirModule) -> Option<&'static str> {
    if !m.cryptosafe_funcs.is_empty() {
        return Some("cryptosafe_funcs");
    }
    let tables = [
        (m.ddg_ranks.is_empty(), "ddg_ranks"),
        (m.dag_schedules.is_empty(), "dag_schedules"),
        (m.intrinsics.is_empty(), "intrinsics"),
        (m.cpu_tiers.is_empty(), "cpu_tiers"),
        (m.tier_variants.is_empty(), "tier_variants"),
    ];
    tables
        .iter()
        .find(|(empty, _)| !empty)
        .map(|&(_, name)| name)
}

pub(super) fn optimize_and_check(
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

pub(super) fn run_ad_opt_pass(
    module: &ZirModule,
    report: &mut MiddleEndReport,
) -> Result<Option<ZirModule>, DriverError> {
    if module.ad_sites.is_empty() {
        return Ok(None);
    }
    let ad_cfg = if module.ad_sites.iter().all(|s| s.use_reals) {
        zed_opt::ad_opt::AdOptConfig::reals()
    } else {
        zed_opt::ad_opt::AdOptConfig::strict_ieee()
    };
    let mut ad_out = zed_opt::ad_opt::optimize_ad_module(module, &ad_cfg)
        .map_err(|e| crate::rt_err(format!("AD middle-end pass failed: {e}")))?;
    report.ad_nodes_eliminated = ad_out.stats.identities_folded
        + ad_out.stats.tuple_projections_folded
        + ad_out.stats.dead_nodes_eliminated;
    ad_out.module.ad_sites.retain(|s| !s.lowered);
    Ok(Some(ad_out.module))
}

impl std::fmt::Display for MiddleEndReport {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "middle-end: level={:?} applied={} law_rewrites={} fusions={} deforested={} \
             cert_steps={} fold_plans={} egraph_funcs={} egraph_merges={} \
             reuse_tokens_paired={} trmc_lowered={} rec_fusions_verified={} \
             proof_unlocks={} niche_unboxed={} ddg_vec={} \
             vectorized_loops={} tier_vector_plans={} intrinsic_vec_rewrites={} bilinear_lowerings={} \
             par_fork_chunks={} placement_decisions={} strategy=",
            self.level,
            self.applied,
            self.law_rewrites,
            self.fusions,
            self.deforested,
            self.cert_steps,
            self.fold_plans,
            self.egraph_funcs,
            self.egraph_merges,
            self.reuse_tokens_paired,
            self.trmc_lowered,
            self.rec_fusions_verified,
            self.proof_unlocks,
            self.niche_unboxed,
            self.ddg_vectorizable,
            self.vectorized_loops,
            self.tier_vector_plans,
            self.intrinsic_vec_rewrites,
            self.bilinear_lowerings,
            self.par_fork_chunks,
            self.placement_decisions,
        )?;
        for byte in &self.strategy_digest[..8] {
            write!(f, "{byte:02x}")?;
        }
        write!(
            f,
            " nodes={}->{} reactive_hot={} reactive_hoisted={} reactive_luts={} reactive_memos={} retained_ports={}",
            self.nodes_before,
            self.nodes_after,
            self.reactive.hot_path_nodes,
            self.reactive.hoisted_nodes,
            self.reactive.static_luts,
            self.reactive.memo_checkpoints,
            self.reactive.retained_ports_admitted,
        )?;
        match self.skipped {
            Some(reason) => write!(f, " skipped={reason}"),
            None => Ok(()),
        }
    }
}
