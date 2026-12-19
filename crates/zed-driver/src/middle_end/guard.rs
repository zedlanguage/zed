//! Module table compatibility guards and certified optimize-and-check helper
//! for [`super`].

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::{OptError, PipelineOptConfig};
use zed_zir::ModuleRcPlan;
use zed_zir::{AliasClass, ZirModule, validate_module};

use super::pass_cert::{MiddleEndPassKind, certify_and_verify_middle_end_pass};
use super::{
    MiddleEndLevel, MiddleEndOutput, MiddleEndReport, OptimizedModule, Optimizer, host_target_kind,
    validate_cryptosafe_fast_path, vector_par_pass,
};
use crate::DriverError;
use crate::oracle_opt::{check_r3_opt_audit, plan_and_verify_opt_rc};

/// Returns `Some("cryptosafe_funcs")` when every function in `m` is tagged
/// `@cryptosafe` (enabling the zero-alloc constant-time fast path), or `None`
/// when the module is eligible for certified middle-end optimization.
#[must_use]
pub fn unsupported_table(m: &ZirModule) -> Option<&'static str> {
    if !m.funcs.is_empty() && all_funcs_cryptosafe(m) {
        Some("cryptosafe_funcs")
    } else {
        None
    }
}

/// Returns `true` iff `m` has at least one function and every `FuncId` in
/// `0..m.funcs.len()` appears in `m.cryptosafe_funcs`.
fn all_funcs_cryptosafe(m: &ZirModule) -> bool {
    let n = m.funcs.len();
    if m.cryptosafe_funcs.len() < n {
        return false;
    }
    if m.cryptosafe_funcs.len() == n
        && m.cryptosafe_funcs
            .iter()
            .enumerate()
            .all(|(i, fid)| fid.0 as usize == i)
    {
        return true;
    }
    let mut covered = vec![false; n];
    let mut count = 0usize;
    for &fid in &m.cryptosafe_funcs {
        let idx = fid.0 as usize;
        if idx < n && !covered[idx] {
            covered[idx] = true;
            count += 1;
        }
    }
    count == n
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
    if module.ad_sites.is_empty() || !module.cryptosafe_funcs.is_empty() {
        return Ok(None);
    }
    let ad_cfg = if module.ad_sites.iter().any(|s| s.use_reals) {
        zed_opt::ad_opt::AdOptConfig::reals()
    } else {
        zed_opt::ad_opt::AdOptConfig::strict_ieee()
    };
    let mut ad_out = match zed_opt::ad_opt::optimize_ad_module(module, &ad_cfg) {
        Ok(v) => v,
        Err(e) => return Err(crate::rt_err(format!("AD middle-end pass failed: {e}"))),
    };
    report.ad_nodes_eliminated = ad_out.stats.identities_folded
        + ad_out.stats.tuple_projections_folded
        + ad_out.stats.dead_nodes_eliminated;
    ad_out.module.ad_sites.retain(|s| !s.lowered);
    certify_and_verify_middle_end_pass(
        MiddleEndPassKind::AdOpt,
        module,
        &ad_out.module,
        report.ad_nodes_eliminated,
    )?;
    report.cert_steps += 1;
    Ok(Some(ad_out.module))
}

pub(super) fn run_reactive_and_stream_passes(
    opt: &mut ZirModule,
    rc: &mut zed_zir::ModuleRcPlan,
    interner: &Interner,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    let reactive_out = super::reactive_pass::run_reactive_middle_end_pass(
        opt,
        interner,
        None,
        zed_stage::reactive::ReactivityProfile::balanced(),
        zed_rt::retained_port::PortRetentionProfile::balanced(),
        &[],
    )?;
    report.reactive = reactive_out.stats;
    if let Some((hoisted_mod, hoisted_rc)) = reactive_out.rewritten {
        (*opt, *rc) = (hoisted_mod, hoisted_rc);
    }
    let sf = super::stream_fuse_pass::run_stream_fuse_pass(opt)?;
    report.stream_plans_fused = sf.plans_optimized;
    report.stream_fuse_certs_verified = sf.certs_verified;
    report.stream_stages_eliminated = sf.stages_eliminated;
    super::vector_par_pass::run_vector_par_passes(opt, interner, report)
}

pub(super) fn run_rec_dp_pass(
    opt: &mut ZirModule,
    rc: &mut zed_zir::ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
) -> Result<(), DriverError> {
    if !allow_rec_transform {
        return Ok(());
    }
    let before = opt.clone();
    let cfg = zed_opt::RecDpConfig::default();
    let stats = match zed_opt::rec_dp_module(opt, interner, &cfg) {
        Ok(v) => v,
        Err(e) => return Err(DriverError::Runtime(format!("rec_dp failed: {e}"))),
    };
    if stats.funcs_lowered > 0 {
        certify_and_verify_middle_end_pass(
            MiddleEndPassKind::RecDp,
            &before,
            opt,
            stats.funcs_lowered,
        )?;
        drop(before);
        report.cert_steps += 1;
        report.rec_dp_lowered += stats.funcs_lowered;
        report.rec_dp_wavefronts += stats.wavefront_lowered;
        reemit_ddg_and_rc(opt, rc, interner, !opt.ddg_ranks.is_empty())?;
    }
    Ok(())
}

pub(super) fn run_wave_o8_pre_fusion_passes(
    opt: &mut ZirModule,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    let pc = zed_opt::canon_primops_validated(opt);
    let p2 = zed_opt::primop_desugar_p2_validated(opt);
    let gcf = zed_opt::fold_gamma_constants_validated(opt);
    let uts = zed_opt::sroa_union_tags_validated(opt);
    let rs = zed_opt::sroa_loop_records_validated(opt);
    let gs = zed_opt::split_gamma_tuples_validated(opt);
    report.gamma_tuples_split = gs.gammas_split;
    let before_o8 = opt.clone();
    let (gr, tl) = zed_opt::run_wave_o8_passes(opt);
    let cse = zed_opt::cse_record_len_validated(opt);
    let fdc = zed_opt::fast_div_const_validated(opt);
    let mqf = zed_opt::fuse_map_queries_validated(opt);
    let sb = zed_opt::fuse_string_builders_validated(opt);
    let dae = zed_opt::eliminate_dead_args_validated(opt);
    let ad = zed_opt::propagate_interproc_arr_domains_validated(opt);
    report.gamma_facts_refined = gr.facts_refined;
    report.theta_licm_hoisted = tl.nodes_hoisted + cse.loads_hoisted;
    let o8_changes = gr.facts_refined
        + tl.nodes_hoisted
        + cse.total_rewrites()
        + p2.total_rewrites()
        + uts.total_rewrites()
        + fdc.total_rewrites()
        + mqf.total_rewrites()
        + sb.total_rewrites()
        + dae.total_rewrites();
    if o8_changes > 0 {
        certify_and_verify_middle_end_pass(MiddleEndPassKind::WaveO8, &before_o8, opt, o8_changes)?;
        report.cert_steps += 1;
    }
    drop(before_o8);
    let gh = zed_opt::hoist_and_sink_gamma_validated(opt);
    let db = zed_opt::narrow_demanded_bits_validated(opt);
    Ok(pc.changed()
        | gcf.changed()
        | rs.changed()
        | ad.changed()
        | fdc.changed()
        | sb.changed()
        | (gs.gammas_split > 0)
        | (o8_changes > 0)
        | gh.changed()
        | db.changed())
}

pub(super) fn run_loop_nest_passes(
    opt: &mut ZirModule,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    let ln = zed_opt::optimize_loop_nests(opt, zed_opt::OptLevel::Release);
    report.nested_reductions_hoisted = ln.report.nested_reductions_hoisted;
    report.iv_mod_strength_reduced = ln.report.iv_mod_strength_reduced;
    report.vectorized_loops += ln.report.data_parallel_loops + ln.report.simd_reduction_loops;
    if ln.report.changed {
        let ln_changes = ln.report.nested_reductions_hoisted
            + ln.report.iv_mod_strength_reduced
            + ln.report.data_parallel_loops
            + ln.report.simd_reduction_loops;
        certify_and_verify_middle_end_pass(
            MiddleEndPassKind::LoopNest,
            opt,
            &ln.module,
            ln_changes.max(1),
        )?;
        report.cert_steps += 1;
        *opt = ln.module;
    }
    let lu = zed_opt::unroll_counted_loops_validated(opt);
    Ok(ln.report.changed | lu.changed())
}

pub(super) fn run_wave_o8_fusion_and_loop_nests(
    opt: &mut ZirModule,
    rc: &mut zed_zir::ModuleRcPlan,
    interner: &Interner,
    allow: bool,
    had_ddg: bool,
    mut needs_rc: bool,
    report: &mut MiddleEndReport,
) -> Result<(), DriverError> {
    needs_rc |= zed_opt::unpack_theta_aggregate_state_validated(opt).slots_unpacked > 0;
    needs_rc |= run_wave_o8_pre_fusion_passes(opt, report)?;
    if needs_rc {
        reemit_ddg_and_replan_rc(opt, rc, interner, had_ddg || !opt.ddg_ranks.is_empty())?;
        needs_rc = false;
    }
    let _ = super::ump8_carrier_codec_pass::run_pass(opt, rc, interner, allow, report)?;
    needs_rc |= run_loop_nest_passes(opt, report)?;
    report.ml = crate::ml_pass::run_ml_pushdown_planners(opt);
    if needs_rc {
        reemit_ddg_and_replan_rc(opt, rc, interner, had_ddg || !opt.ddg_ranks.is_empty())?;
    }
    Ok(())
}

#[cfg(test)]
pub(super) fn run_wave_o8_and_loop_nest_passes(
    opt: &mut ZirModule,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    let a = run_wave_o8_pre_fusion_passes(opt, report)?;
    let b = run_loop_nest_passes(opt, report)?;
    Ok(a | b)
}
fn reemit_ddg_and_rc(
    opt: &mut ZirModule,
    rc: &mut zed_zir::ModuleRcPlan,
    interner: &Interner,
    reemit_ddg: bool,
) -> Result<(), DriverError> {
    if reemit_ddg {
        crate::ddg_emit::emit_module_ddg_ranks(opt, interner)?;
    }
    *rc = super::validate_and_plan_rc(opt)?;
    Ok(())
}

pub(super) fn run_contify_scc_pass(
    opt: &mut ZirModule,
    rc: &mut zed_zir::ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
) -> Result<(), DriverError> {
    if !allow_rec_transform || !opt.cryptosafe_funcs.is_empty() {
        return Ok(());
    }
    let saved_ddg = std::mem::take(&mut opt.ddg_ranks);
    let cs_cfg = zed_opt::ContifySccConfig::release();
    let cs = match zed_opt::contify_scc_module(opt, interner, &cs_cfg) {
        Ok(v) => v,
        Err(e) => {
            opt.ddg_ranks = saved_ddg;
            return Err(DriverError::Runtime(format!("contify_scc failed: {e}")));
        }
    };
    if cs.stats.sccs_contified > 0 {
        let audit = match zed_verify::verify_contify_scc_cert(opt, &cs.module, &cs.cert, interner) {
            Ok(v) => v,
            Err(e) => {
                return Err(DriverError::Runtime(format!(
                    "contify_scc verify failed: {e}"
                )));
            }
        };
        crate::oracle_opt::ensure_proved_grade(audit.grade)?;
        report.contify_sccs_fused = audit.groups_verified;
        report.contify_scc_funcs_fused = audit.funcs_fused;
        *opt = cs.module;
        reemit_ddg_and_rc(opt, rc, interner, !saved_ddg.is_empty())?;
    } else {
        opt.ddg_ranks = saved_ddg;
    }
    Ok(())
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

/// Verifies every `@cryptosafe` function reference points to a live function body
/// region in `O(|cryptosafe_funcs|)` with zero heap allocations on valid modules.
pub(super) fn validate_cryptosafe_entries(module: &ZirModule) -> Result<(), DriverError> {
    for &fid in &module.cryptosafe_funcs {
        let valid = module
            .funcs
            .get(fid)
            .is_some_and(|f| module.regions.get(f.body).is_some());
        if !valid {
            return Err(DriverError::Runtime(format!(
                "invalid @cryptosafe function entry `{fid:?}`"
            )));
        }
    }
    Ok(())
}

/// Fast path when middle-end optimization is skipped for an unsupported table (e.g. all-`@cryptosafe`).
pub(super) fn run_unsupported_table_path(
    module: &ZirModule,
    interner: &Interner,
    table: &'static str,
    level: MiddleEndLevel,
    mut report: MiddleEndReport,
) -> Result<MiddleEndOutput, DriverError> {
    if table == "cryptosafe_funcs" {
        validate_cryptosafe_entries(module)?;
        let fast = validate_cryptosafe_fast_path(host_target_kind())?;
        report.strategy_digest = fast.strategy_digest;
        report.codegen_strategy_digest = fast.codegen_strategy_digest;
        report.proof_unlocks = fast.catalog_unlocks;
    }
    report.skipped = Some(table);
    let has_tier_meta = !module.cpu_tiers.is_empty()
        || !module.intrinsics.is_empty()
        || !module.tier_variants.is_empty();
    if level == MiddleEndLevel::Release && has_tier_meta {
        vector_par_pass::run_tier_vector_plan_only(module, interner, &mut report)?;
    }
    Ok(MiddleEndOutput {
        optimized: None,
        report,
        egraph_certs: Vec::new(),
    })
}

#[cfg(test)]
#[path = "guard_tests.rs"]
mod tests;

pub(super) fn reemit_ddg_and_replan_rc(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    reemit_ddg: bool,
) -> Result<(), DriverError> {
    if reemit_ddg {
        crate::ddg_emit::emit_module_ddg_ranks(opt, interner)?;
    }
    validate_module(opt).map_err(OptError::from)?;
    *rc = plan_and_verify_opt_rc(opt)?;
    Ok(())
}
