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
#[must_use]
pub fn unsupported_table(m: &ZirModule) -> Option<&'static str> {
    let tables = [
        (m.ddg_ranks.is_empty(), "ddg_ranks"),
        (m.theta_plans.is_empty(), "theta_plans"),
        (m.frame_plans.is_empty(), "frame_plans"),
        (m.patch_plans.is_empty(), "patch_plans"),
        (m.splice_plans.is_empty(), "splice_plans"),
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
