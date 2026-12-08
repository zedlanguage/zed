//! Direct memoized partial evaluator (`mix`), exact `StageLimits(W, M)` metering,
//! Jones's Trick dispatch specialization, Hint Ceiling & Proof Erasure, 1st
//! Futamura projection, and proof-backed equivalence verification
//! (`R7-01/mix-eval`, `design/05-02 §2.9–§4.5`, `design/06-01`).
//!
//! Every traversal is strictly iterative (`O(V + E)` worklist, zero native
//! recursion) and delegates pure static evaluation to the single shared
//! `zed-kernel` evaluator under explicit `StageLimits(W, M)`.

#![forbid(unsafe_code)]

pub(crate) mod dce;
mod dce_live;
mod dce_par;
mod engine;
mod env;
mod equiv;
mod equiv_domain;
mod eval_cast_const;
mod eval_kernel;
mod eval_zir;
mod local_hash;
mod prim_fold;
mod rewrite;
mod rewrite_match;
mod spec_call;
mod structured;
mod structured_par;
mod theta_unroll;
mod trick_emit;

use thiserror::Error;
use zed_ds::Id;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::{AliasClass, FuncId, NodeId, ZirModule, alpha_hash_module, validate_module};

use crate::bta::{BtaConfig, BtaError, BtaSeeds, BtaSummary, StageLevel, analyze_bta};
use crate::memo::{MixCacheTelemetry, MixResidualCache};
use crate::residual::{ResidualZir, plan_and_verify_rc};
use crate::spec::{DEFAULT_K_SPEC, SpecArg};
use crate::{StageError, StageLimits, StagedUnit};

pub(crate) use self::equiv::verify_rt_projection_equivalence;
pub use self::equiv::{
    DOM_EQUIV_CERT, EquivConfig, EquivStatus, EquivalenceCert, EquivalenceMismatch, FuncEquivProof,
    RewritePlan, apply_structural_rewrite, format_const_witness, verify_mix_equivalence,
    verify_source_rewrite_equivalence,
};

/// Default recursive varying-argument unfolding depth `D_spec` for `mix`
/// before loop-invariant-preserving parameter widening (`design/05-02 §2.10(3)`).
pub const DEFAULT_MIX_D_SPEC: usize = 4;

/// Policy when partial evaluation reaches an explicit [`StageLimits`] bound
/// (`W` work units or `M` memory bytes) — zero hidden heuristic cutoffs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum MixBudgetPolicy {
    /// Fail closed immediately with [`StageError::WorkLimitExceeded`] or
    /// [`StageError::MemoryLimitExceeded`] (`@inline(#always)` / strict staging).
    #[default]
    AbortOnLimit,
    /// Stop further unfolding/specialization at the exact `(W, M)` boundary and
    /// cleanly emit remaining nodes as valid residual ZIR (`@inline(#auto)`).
    ResidualizeOnLimit,
}

/// Deterministic configuration for direct memoized partial evaluation (`mix`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MixConfig {
    /// Explicit partial-evaluation work (`W`) and memory (`M`) resource bounds.
    pub limits: StageLimits,
    /// Behavior when `limits` (`W` or `M`) is reached.
    pub budget_policy: MixBudgetPolicy,
    /// Underlying BTA & finite-domain admission configuration.
    pub bta: BtaConfig,
    /// Maximum recursive varying-argument specialization depth `D_spec` before widening.
    pub max_spec_depth: usize,
    /// Maximum specialized clones per source function `K_spec` before canonical fallback.
    pub max_spec_clones: usize,
    /// Enable Jones's Trick finite-domain specialization dispatch (`§3.5`).
    pub enable_jones_trick: bool,
    /// Enable static `Theta` loop unrolling (supports 1st Futamura projection).
    pub enable_theta_unroll: bool,
    /// Enable complete compile-time `Proof` node erasure (`§3.7`).
    pub erase_proofs: bool,
}

impl Default for MixConfig {
    fn default() -> Self {
        let limits = StageLimits::default();
        Self {
            limits,
            budget_policy: MixBudgetPolicy::AbortOnLimit,
            bta: BtaConfig {
                limits,
                ..BtaConfig::default()
            },
            max_spec_depth: DEFAULT_MIX_D_SPEC,
            max_spec_clones: DEFAULT_K_SPEC,
            enable_jones_trick: true,
            enable_theta_unroll: true,
            erase_proofs: true,
        }
    }
}

impl MixConfig {
    /// Returns a configuration whose `limits` and nested `bta.limits` are synchronized.
    #[must_use]
    pub const fn with_limits(mut self, limits: StageLimits) -> Self {
        self.limits = limits;
        self.bta.limits = limits;
        self
    }

    /// Returns a configuration using `policy` at the exact `StageLimits(W, M)` boundary.
    #[must_use]
    pub const fn with_budget_policy(mut self, policy: MixBudgetPolicy) -> Self {
        self.budget_policy = policy;
        self
    }
}

/// Deterministic telemetry emitted by direct partial evaluation (`mix`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MixStats {
    /// Abstract partial-evaluation work units consumed (`<= W`).
    pub work_used: u64,
    /// Abstract residual graph bytes accounted (`<= M`).
    pub mem_used: usize,
    /// Number of value edges folded to compile-time constants.
    pub folded_values: usize,
    /// Number of `Gamma` branch regions pruned statically.
    pub pruned_branches: usize,
    /// Number of compile-time `Proof` nodes completely erased from `ResidualZir`.
    pub erased_proof_nodes: usize,
    /// Number of static hint `Gamma` guards resolved during staging.
    pub resolved_hint_guards: usize,
    /// Number of Jones's Trick finite-domain dispatches emitted.
    pub tricks_applied: usize,
    /// Number of static-trip-count `Theta` loops fully eliminated by unrolling.
    pub loops_unrolled: usize,
    /// Number of specialized callee functions emitted.
    pub specialized_funcs: usize,
    /// Number of recursive specialization knots tied via the active call stack.
    pub recursive_knots_tied: usize,
    /// Number of recursive calls widened under `D_spec` preserving loop-invariant args.
    pub widened_calls: usize,
    /// Number of unreachable functions eliminated by post-specialization tree-shaking.
    pub tree_shake_funcs_removed: usize,
    /// Number of unreachable regions eliminated by post-specialization tree-shaking.
    pub tree_shake_regions_removed: usize,
    /// Number of unreachable nodes eliminated by post-specialization tree-shaking.
    pub tree_shake_nodes_removed: usize,
    /// `true` iff `ResidualizeOnLimit` stopped specialization at an exact `(W, M)` bound.
    pub residualized_on_limit: bool,
    /// Snapshot of [`MixResidualCache`] telemetry after the pass completed.
    pub cache_telemetry: MixCacheTelemetry,
}

/// Errors produced by direct memoized partial evaluation (`mix`).
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum MixError {
    /// Underlying ZIR validation, RC planning, or `StageLimits(W, M)` error.
    #[error(transparent)]
    Stage(#[from] StageError),
    /// Binding-time analysis, Hint Ceiling, or subterm guard error.
    #[error(transparent)]
    Bta(#[from] BtaError),
    /// A static compile-time hint `Gamma` guard could not be resolved statically (`§3.7`).
    #[error("static hint guard at {node} in {func} did not resolve statically")]
    UnresolvedHintGuard {
        /// Offending `Gamma` node.
        node: NodeId,
        /// Enclosing function.
        func: FuncId,
    },
    /// Invalid target function passed to [`mix_function`].
    #[error("target function {func} out of bounds (module has {count} functions)")]
    TargetFuncOutOfBounds {
        /// Requested function handle.
        func: FuncId,
        /// Function count in the source module.
        count: usize,
    },
}

/// Complete validated output of direct memoized partial evaluation (`mix`).
#[derive(Clone, Debug)]
pub struct MixOutput {
    /// Validated `ResidualZir` with verified Perceus `ModuleRcPlan` and side-table.
    pub residual: ResidualZir,
    /// Settled [`BtaSummary`] governing this specialization pass.
    pub bta: BtaSummary,
    /// Deterministic telemetry counters and cache statistics.
    pub stats: MixStats,
    /// Canonical α-invariant BLAKE3 hash of `residual.residual_module`.
    pub residual_hash: Digest,
    /// Canonical BLAKE3 digest of `cache` state after the pass completed.
    pub cache_state_digest: Digest,
}

/// Runs direct memoized partial evaluation (`mix`) over an entire `PreSpecZir`
/// module, driven by [`analyze_bta`], governed strictly by `config.limits`, and
/// sharing specialized residuals via `cache`.
pub fn mix_module(
    pre_spec: &ZirModule,
    seeds: &BtaSeeds,
    interner: &mut Interner,
    config: MixConfig,
    cache: &mut MixResidualCache,
) -> Result<MixOutput, MixError> {
    let mut synced_cfg = config;
    synced_cfg.bta.limits = config.limits;
    validate_module(pre_spec).map_err(StageError::InvalidZir)?;
    let (pre_spec_hash, bta, l1_ctx) =
        prepare_mix_context(pre_spec, seeds, interner, synced_cfg.bta)?;

    let mut run = engine::run_mix_pass(
        pre_spec,
        &bta,
        seeds,
        l1_ctx,
        None,
        &[],
        interner,
        synced_cfg,
        cache,
    )?;
    finalize_mix_output(pre_spec_hash, bta, &mut run, None, interner, cache)
}

/// Runs direct memoized partial evaluation (`mix`) specializing `target` against
/// explicit `static_args` (e.g. 1st Futamura projection specializing an interpreter
/// against a static program), promoting static parameter positions in [`BtaSeeds`].
pub fn mix_function(
    pre_spec: &ZirModule,
    target: FuncId,
    static_args: &[SpecArg],
    seeds: &BtaSeeds,
    interner: &mut Interner,
    config: MixConfig,
    cache: &mut MixResidualCache,
) -> Result<MixOutput, MixError> {
    validate_module(pre_spec).map_err(StageError::InvalidZir)?;
    if target.index() >= pre_spec.funcs.len() {
        return Err(MixError::TargetFuncOutOfBounds {
            func: target,
            count: pre_spec.funcs.len(),
        });
    }
    let mut aug_seeds = seeds.clone();
    for (idx, arg) in static_args.iter().enumerate() {
        if !arg.is_dynamic()
            && let Ok(slot) = u32::try_from(idx)
            && !aug_seeds.untrusted_params.contains(&(target, slot))
            && !aug_seeds.secret_params.contains(&(target, slot))
            && !aug_seeds.cryptosafe_funcs.contains(&target)
        {
            aug_seeds
                .static_params
                .insert((target, slot), StageLevel::COMPILE_TIME);
        }
    }
    let mut synced_cfg = config;
    synced_cfg.bta.limits = config.limits;
    let (pre_spec_hash, bta, l1_ctx) =
        prepare_mix_context(pre_spec, &aug_seeds, interner, synced_cfg.bta)?;
    let mut run = engine::run_mix_pass(
        pre_spec,
        &bta,
        &aug_seeds,
        l1_ctx,
        Some(target),
        static_args,
        interner,
        synced_cfg,
        cache,
    )?;
    finalize_mix_output(pre_spec_hash, bta, &mut run, Some(target), interner, cache)
}

/// Runs direct memoized partial evaluation (`mix`) directly over an elaborated
/// [`StagedUnit`], automatically extracting [`BtaSeeds`] (`@cryptosafe`, `#untrusted`,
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
    let mut synced_cfg = config;
    synced_cfg.bta.limits = config.limits;
    let (pre_spec_hash, bta, l1_ctx) =
        prepare_mix_context(&elab.module, &seeds, interner, synced_cfg.bta)?;
    let _ = cache.absorb_spec_dedup(&unit.spec_dedup.table, l1_ctx, config.limits);
    let mut run = engine::run_mix_pass(
        &elab.module,
        &bta,
        &seeds,
        l1_ctx,
        None,
        &[],
        interner,
        synced_cfg,
        cache,
    )?;
    let out = finalize_mix_output(pre_spec_hash, bta, &mut run, None, interner, cache)?;
    Ok(Some(out))
}

fn prepare_mix_context(
    module: &ZirModule,
    seeds: &BtaSeeds,
    interner: &Interner,
    bta_cfg: BtaConfig,
) -> Result<(Digest, BtaSummary, Digest), MixError> {
    let pre_spec_hash = alpha_hash_module(module, interner).map_err(StageError::InvalidZir)?;
    let bta = analyze_bta(module, seeds, interner, bta_cfg)?;
    let l1_ctx = compute_l1_context_digest(pre_spec_hash, bta.digest());
    Ok((pre_spec_hash, bta, l1_ctx))
}

fn compute_l1_context_digest(pre_spec_hash: Digest, bta_digest: Digest) -> Digest {
    let mut h = Hasher::new(Domain::Value);
    h.write_tag(crate::memo::DOM_MIX_L1_KEY);
    h.write_digest(pre_spec_hash);
    h.write_digest(bta_digest);
    h.finish()
}

fn finalize_mix_output(
    pre_spec_hash: Digest,
    bta: BtaSummary,
    run: &mut engine::MixRunRaw,
    target_func: Option<FuncId>,
    interner: &Interner,
    cache: &MixResidualCache,
) -> Result<MixOutput, MixError> {
    let (iv_folded_mod, iv_folded) =
        crate::interval_set_pe::fold_static_interval_sets(std::mem::take(&mut run.module))
            .map_err(StageError::InvalidZir)?;
    run.stats.folded_values = run.stats.folded_values.saturating_add(iv_folded);
    let compacted = dce::compact_dead_pure_nodes(iv_folded_mod).map_err(StageError::InvalidZir)?;
    let (mut shaken, ts_stats) = crate::tree_shake::shake_mix_module(compacted, target_func)?;
    if let Some(orig_target) = target_func
        && let Some(new_target) = ts_stats.remapped_func(orig_target)
        && let Some(fdef) = shaken.funcs.get_mut(new_target)
    {
        fdef.exported = true;
    }
    run.stats.tree_shake_funcs_removed = ts_stats.funcs_removed;
    run.stats.tree_shake_regions_removed = ts_stats.regions_removed;
    run.stats.tree_shake_nodes_removed = ts_stats.nodes_removed;
    for fact in &mut shaken.edge_facts {
        fact.alias = AliasClass::Unknown;
    }
    validate_module(&shaken).map_err(StageError::InvalidZir)?;
    let rc_plan = plan_and_verify_rc(&mut shaken).map_err(StageError::RcPlan)?;
    let residual_hash = alpha_hash_module(&shaken, interner).map_err(StageError::InvalidZir)?;
    run.stats.cache_telemetry = cache.telemetry();
    let cache_state_digest = cache.state_digest();
    let residual = ResidualZir {
        pre_spec_hash,
        residual_module: shaken,
        residual_rc_plan: rc_plan,
        side_table: std::mem::take(&mut run.side_table),
        folded_values: run.stats.folded_values,
        pruned_branches: run.stats.pruned_branches,
        tree_shake_stats: ts_stats,
    };
    Ok(MixOutput {
        residual,
        bta,
        stats: run.stats,
        residual_hash,
        cache_state_digest,
    })
}

#[cfg(test)]
mod tests {
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{
        ApplyTarget, ConstVal, EdgeFact, FuncDef, FuncId, KeyPath, ModuleBuilder, NodeId,
        OriginDescriptor, ParamSpec, RegionId, RegionKind, ValueId, ValueKeyPath, ZirError,
        ZirType,
    };

    use super::{dce, eval_zir, local_hash};
    use crate::StageLimits;

    #[test]
    fn internal_dce_fail_closed_edges() {
        let mut interner = Interner::new();
        let (sp, int_f, fn_n) = (
            Span::synthetic(),
            EdgeFact::typed(ZirType::Int),
            interner.intern("k"),
        );
        let mut b = ModuleBuilder::new();
        let (_, rid, _) =
            b.begin_function(fn_n, &[], true, sp)
                .unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let (_, c1) = b
            .emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)
            .unwrap_or((NodeId(0), ValueId(0)));
        let _ = b.emit_const(rid, ConstVal::Int(Int::from(2)), int_f, sp);
        assert!(b.set_region_results(rid, &[c1]).is_ok());
        let mut m_kp = b.finish();
        m_kp.keypaths.push(ValueKeyPath::root(
            ValueId(0),
            KeyPath::root(),
            OriginDescriptor::synthetic(),
        ));
        assert!(dce::compact_dead_pure_nodes(m_kp.clone()).is_ok());
        let mut bad_body = m_kp;
        bad_body.keypaths.clear();
        let bad_fid = bad_body.funcs.push(FuncDef {
            name: fn_n,
            body: RegionId(99),
            exported: false,
            span: sp,
        });
        assert!(matches!(
            dce::compact_dead_pure_nodes(bad_body.clone()),
            Err(ZirError::RegionOutOfBounds { .. })
        ));
        assert_eq!(
            eval_zir::eval_zir_func_metered(
                &bad_body,
                bad_fid,
                &[],
                &mut interner,
                StageLimits::default()
            ),
            Err(eval_zir::ZirEvalStop::UnsupportedOp)
        );
    }

    #[test]
    fn internal_local_hash_fail_closed_edges() {
        let mut interner = Interner::new();
        let (sp, int_f, fn_n) = (
            Span::synthetic(),
            EdgeFact::typed(ZirType::Int),
            interner.intern("lh"),
        );
        let mut bl = ModuleBuilder::new();
        let (lf, lr, _) = bl
            .begin_function(fn_n, &[ParamSpec::new(int_f.clone())], true, sp)
            .unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let (_, lp) = bl
            .emit_load_param(lr, 0, int_f.clone(), sp)
            .unwrap_or((NodeId(0), ValueId(0)));
        let one = std::slice::from_ref(&int_f);
        let (_, ind) = bl
            .emit_apply(lr, ApplyTarget::Indirect, &[lp], one, sp)
            .unwrap_or((NodeId(0), Vec::new()));
        let (_, dmiss) = bl
            .emit_apply(lr, ApplyTarget::Direct(FuncId(99)), &ind, one, sp)
            .unwrap_or((NodeId(0), Vec::new()));
        assert!(bl.create_region(RegionKind::GammaBranch, &[]).is_ok());
        assert!(bl.set_region_results(lr, &dmiss).is_ok());
        let mut ml = bl.finish();
        if let Some(reg) = ml.regions.get_mut(lr) {
            reg.nodes.push(NodeId(999));
            reg.results.push(ValueId(999));
        }
        let z = zed_hash::Digest::ZERO;
        let h1 = local_hash::hash_specialized_body(&ml, lf, lr, z, &[0], &interner);
        let h2 = local_hash::hash_specialized_body(&ml, lf, RegionId(999), z, &[], &interner);
        assert_ne!(h1.0, h2.0);
        assert!(local_hash::extract_pure_const_body(&ml, RegionId(999)).is_none());
        let mut mc = ModuleBuilder::new();
        let (_, cr, _) =
            mc.begin_function(fn_n, &[], true, sp)
                .unwrap_or((FuncId(0), RegionId(0), Vec::new()));
        let (_, ck) = mc
            .emit_const(cr, ConstVal::Int(Int::from(1)), int_f, sp)
            .unwrap_or((NodeId(0), ValueId(0)));
        assert!(mc.set_region_results(cr, &[ck]).is_ok());
        let mut mmc = mc.finish();
        if let Some(reg) = mmc.regions.get_mut(cr) {
            reg.nodes.push(NodeId(999));
        }
        assert!(local_hash::extract_pure_const_body(&mmc, cr).is_none());
    }
}
