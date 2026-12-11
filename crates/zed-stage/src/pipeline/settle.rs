//! Publish specialized code and the settled call-graph facts for a checked unit.
#![forbid(unsafe_code)]

use zed_check::{TypedUnit, check_top_level_indexed_defs_unit};
use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_syntax::ParseOutput;
use zed_syntax::ast::ExprId;
use zed_zir::ZirModule;

use crate::bta::{BtaError, analyze_bta, extract_staged_bta_seeds};
use crate::dag::{CompileDag, CompileNodeId, CompileNodeKind};
use crate::dag_build::BuiltUnitDag;
use crate::eval_r1::PureFnTable;
use crate::fact_wave::{FactWaveError, FactWaveReport, verify_staged_fact_waves};
use crate::interleave::CallableResidualView;
use crate::mix::{MixConfig, MixError, MixOutput, mix_classified};
use crate::pipeline::InterleavedExecutor;
use crate::pipeline_pe::{elaborate_and_verify_folded, run_unit_specialization};
use crate::rec_effects::{
    RecEffectsTable, enforce_verified_rec_effects, publish_rec_effects_from_typed,
};
use crate::unit_env::ElabFoldOut;
use crate::unit_env_prune::prune_resolved_builtin_method_errors;
use crate::{MixResidualCache, StageError, StageLimits, StagedUnit};

/// Results of the production partial evaluator, indexed in the original unit.
#[derive(Debug, Default)]
pub struct ProductionStaging {
    /// Units prepared in multi-unit heartbeat batches during workspace linking.
    pub parallel_link_units: usize,
    /// Number of input ZIR nodes classified by binding-time analysis.
    pub bta_analyzed: usize,
    /// Total content-addressed hits in the per-unit mix cache.
    pub mix_cache_hits: u64,
    /// Number of specialized functions emitted by mix before tree shaking.
    pub mix_specializations: usize,
    /// Additional nodes removed from the published residual by the mix pass.
    pub mix_nodes_eliminated: usize,
    /// Number of monotone propagation waves executed.
    pub fact_waves_run: usize,
    /// Quiescent specialized call-graph facts for downstream consumers.
    pub facts: Option<FactWaveReport>,
    /// Graph addressed by source residual queries, captured before target-specific
    /// tree shaking and driver certificate attachment can change its handles and hash.
    pub queried_residual: Option<crate::ResidualZir>,
    /// Compile-time residual views in declaration order.
    pub residual_views: Vec<CallableResidualView>,
    /// Sealed post-`mix` `@decides` reflection and `ProofKernel` `#chain` summary (`None` on clean units).
    pub decides: Option<Box<crate::decides_wire::DecidesWireSummary>>,
}

pub(super) fn specialize(
    frontend: (&ParseOutput, &ResolvedUnit, &mut TypedUnit),
    dag_out: &super::InterleavedDagOut,
    active_pure_fns: &PureFnTable,
    built: &mut BuiltUnitDag,
    rec_effects: &mut RecEffectsTable,
    interner: &mut Interner,
    limits: StageLimits,
) -> Result<
    (
        ElabFoldOut,
        crate::SpecializedUnit,
        crate::DeduplicatedSpecUnit,
    ),
    StageError,
> {
    let (parsed, resolved, typed) = frontend;
    let mut folded = elaborate_and_verify_folded(
        parsed,
        resolved,
        typed,
        &dag_out.known,
        &dag_out.pruned_if_arms,
        &active_pure_fns.settled_zero_arg,
        &dag_out.metrics.refused_cycles,
        rec_effects,
        limits,
        interner,
    )?;
    let spec = run_unit_specialization(
        parsed,
        resolved,
        typed,
        &dag_out.known,
        active_pure_fns,
        interner,
        built,
        &dag_out.metrics.refused_cycles,
        limits,
    );
    let spec_dedup = crate::spec_dedup::apply_staged(
        (parsed, resolved, typed, &spec),
        (&dag_out.known, &active_pure_fns.settled_zero_arg, limits),
        (&mut folded, rec_effects),
        interner,
    )?;
    Ok((folded, spec, spec_dedup))
}

pub(crate) fn finish(
    mut unit: StagedUnit,
    interner: &mut Interner,
    limits: StageLimits,
) -> Result<StagedUnit, StageError> {
    let Some(elab) = &unit.elaborated else {
        return Ok(unit);
    };
    let mut cache = MixResidualCache::with_limits(limits);
    // These attachments reference pre-compaction IDs. Keep the certified residual
    // when the mix builder cannot transfer them to its new arenas.
    let cfg = MixConfig::default().with_limits(limits);
    let seeds = extract_staged_bta_seeds(&unit, interner);
    let protected = match analyze_bta(&elab.module, &seeds, interner, cfg.bta)
        .map_err(|e| mix_error(e.into()))
    {
        Ok(bta) => {
            unit.staging.bta_analyzed = bta.nodes.len();
            let protected = super::queries::protected_callables(interner, &bta, &seeds);
            if mix_can_rebuild(&elab.module)
                && let Some(base) = &unit.residual
            {
                let result = mix_classified(
                    &elab.module,
                    &seeds,
                    (base.pre_spec_hash, bta),
                    cfg,
                    &unit.spec_dedup.table,
                    &mut cache,
                    interner,
                );
                match result.map_err(mix_error) {
                    Ok(out) => publish_candidate(&mut unit, out),
                    Err(err) if is_budget_limit(&err) => {}
                    Err(err) => return Err(err),
                }
            }
            Some(protected)
        }
        Err(err) if is_budget_limit(&err) => None,
        Err(err) => return Err(err),
    };
    match verify_staged_fact_waves(&unit, interner, limits).map_err(fact_wave_error) {
        Ok(facts) => {
            unit.staging.fact_waves_run = facts.waves_run;
            unit.staging.facts = Some(facts);
        }
        Err(err) if is_budget_limit(&err) => {}
        Err(err) => return Err(err),
    }
    super::queries::publish(&mut unit, interner, &cache, protected.as_ref());
    if !unit.staging.residual_views.is_empty() {
        unit.staging.queried_residual = unit.residual.clone();
    }
    crate::decides_wire::run_unit_decides(&mut unit, interner, limits);
    Ok(unit)
}

const fn is_budget_limit(err: &StageError) -> bool {
    matches!(
        err,
        StageError::WorkLimitExceeded { .. } | StageError::MemoryLimitExceeded { .. }
    )
}

fn fact_wave_error(err: FactWaveError) -> StageError {
    match err {
        FactWaveError::Stage(e) => e,
        other => StageError::Specialization(other.to_string()),
    }
}

fn publish_candidate(unit: &mut StagedUnit, out: MixOutput) {
    let telemetry = out.stats.cache_telemetry;
    unit.staging.mix_cache_hits = telemetry.l1_hits + telemetry.l2_hits;
    unit.staging.mix_specializations = out.stats.specialized_funcs;
    if unit.spec_dedup.canonical_to_func.is_empty()
        && unit.typed.termination_table().verdicts.values().all(|v| {
            !v.is_total_annotated
                && !v.is_preallocated
                && v.fuel_limit.is_none()
                && v.size_change_graphs.is_empty()
        })
        && let Some(old) = unit.residual.as_ref()
        && out.residual.residual_module.nodes.len() < old.residual_module.nodes.len()
    {
        unit.staging.mix_nodes_eliminated =
            old.residual_module.nodes.len() - out.residual.residual_module.nodes.len();
        unit.residual = Some(out.residual);
    }
}

fn mix_can_rebuild(module: &ZirModule) -> bool {
    module.keypaths.is_empty()
        && module.remaps.is_empty()
        && module.ddg_ranks.is_empty()
        && !module.has_attached_plans()
        && !module.has_par_fork_plans()
        && module.intrinsics.is_empty()
        && module.cryptosafe_funcs.is_empty()
        && module.memoized_funcs.is_empty()
        && module.cpu_tiers.is_empty()
        && module.tier_variants.is_empty()
        && module.foreign_imports.is_empty()
        && module.c_exports.is_empty()
        && module.linalg_tags.is_empty()
        && module.ad_sites.is_empty()
}

fn mix_error(error: MixError) -> StageError {
    match error {
        MixError::Stage(e) | MixError::Bta(BtaError::Stage(e)) => e,
        other => StageError::Specialization(other.to_string()),
    }
}

/// Runs direct memoized partial evaluation (`mix`) directly over an elaborated
/// [`StagedUnit`], automatically extracting [`crate::bta::BtaSeeds`] (`@cryptosafe`, `#untrusted`,
/// `@hash` pinned ports, `T::shape` triggers, and compile-time hint reads) and
/// absorbing pre-settled [`crate::SpecDedupTable`] entries into `cache`.
pub fn mix_staged_unit(
    unit: &StagedUnit,
    interner: &mut Interner,
    config: MixConfig,
    cache: &mut MixResidualCache,
) -> Result<Option<MixOutput>, MixError> {
    let Some(elab) = unit.elaborated.as_ref() else {
        return Ok(None);
    };
    let seeds = crate::bta::extract_staged_bta_seeds(unit, interner);
    let cfg = config.with_limits(config.limits);
    let hash =
        zed_zir::alpha_hash_module(&elab.module, interner).map_err(StageError::InvalidZir)?;
    let bta = analyze_bta(&elab.module, &seeds, interner, cfg.bta)?;
    mix_classified(
        &elab.module,
        &seeds,
        (hash, bta),
        cfg,
        &unit.spec_dedup.table,
        cache,
        interner,
    )
    .map(Some)
}

/// Finalizes contracts, top-level indexed defs, pruned-branch diagnostics,
/// user facets, and verified recursive effect summaries on a checked unit.
pub(crate) fn finalize_unit_effects(
    (parsed, resolved, source, interner): (
        &ParseOutput,
        &mut ResolvedUnit,
        Option<&str>,
        &mut Interner,
    ),
    (pruned_dead_exprs, dag, typed): (&[ExprId], &mut CompileDag, &mut TypedUnit),
    taint_cfg: Option<&zed_check::taint::TaintConfig>,
) -> RecEffectsTable {
    let (ast, decls) = (&parsed.arena, parsed.top_decls.as_slice());
    zed_check::contracts::check_contracts(typed, ast, decls, resolved, interner, source);
    check_top_level_indexed_defs_unit(typed, ast, decls, resolved, interner, source);
    zed_check::ffi::wire::wire_check_unit_ffi(typed, ast, decls, interner);
    prune_resolved_builtin_method_errors(ast, typed, interner, pruned_dead_exprs, resolved);
    zed_check::facet_wire::check_typed_unit_facets_with_taint(
        typed, ast, decls, resolved, interner, taint_cfg,
    );
    zed_check::theories_wire::check_unit_theories(typed, ast, decls, resolved, interner);
    let rec_effects = publish_rec_effects_from_typed(
        &parsed.arena,
        &parsed.top_decls,
        resolved,
        typed,
        interner,
        dag,
    );
    enforce_verified_rec_effects(typed, &rec_effects, interner);
    rec_effects
}

/// Solves a purely `Iterable` `Sig(DefId)` SCC via `zed-check`'s Bourdoncle
/// WTO return-type fixpoint before downstream single-pass body checks execute.
pub(crate) fn solve_sig_iterable_scc(
    exec: &mut InterleavedExecutor<'_>,
    dag: &CompileDag,
    members: &[CompileNodeId],
    wto: &[zed_ds::WtoElem],
) -> bool {
    let mut scc_decls = Vec::with_capacity(members.len());
    for &m in members {
        let Some(CompileNodeKind::Sig(def_id)) = dag.node(m).map(|n| &n.kind) else {
            return true;
        };
        let Some(&decl_id) = exec.def_to_decl.get(def_id) else {
            return true;
        };
        scc_decls.push(decl_id);
    }
    if scc_decls.is_empty() {
        return true;
    }
    let scc_graph = dag.build_iterable_subgraph(members);
    zed_check::rec::infer_recursive_fn_scc_wto(exec.env, &exec.inputs, &scc_decls, &scc_graph, wto);
    true
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_zir::FuncId;

    use super::*;
    use crate::compile_unit_interleaved;

    #[test]
    fn settle_error_mapping_and_missing_elab_paths() {
        let work_err = StageError::WorkLimitExceeded { limit: 2 };
        let mem_err = StageError::MemoryLimitExceeded { limit: 8 };
        let spec_err = StageError::Specialization("boom".to_owned());
        assert!(is_budget_limit(&work_err));
        assert!(is_budget_limit(&mem_err));
        assert!(!is_budget_limit(&spec_err));
        assert_eq!(mix_error(MixError::Stage(work_err.clone())), work_err);
        assert_eq!(
            mix_error(MixError::Bta(BtaError::Stage(mem_err.clone()))),
            mem_err
        );
        assert!(matches!(
            mix_error(MixError::TargetFuncOutOfBounds {
                func: FuncId(9),
                count: 1,
            }),
            StageError::Specialization(_)
        ));
        assert_eq!(
            fact_wave_error(FactWaveError::Stage(work_err.clone())),
            work_err
        );
        assert!(matches!(
            fact_wave_error(FactWaveError::DuplicateSeed {
                id: crate::CanonicalSpecId::Shared(0),
            }),
            StageError::Specialization(_)
        ));
        let mut interner = Interner::new();
        let bad = compile_unit_interleaved(
            FileId(0),
            "bad: int = true;\n",
            &mut interner,
            StageLimits::default(),
        )
        .expect("bad unit returns StagedUnit");
        let mut cache = MixResidualCache::default();
        assert!(
            mix_staged_unit(&bad, &mut interner, MixConfig::default(), &mut cache)
                .expect("ok none")
                .is_none()
        );
    }
}
