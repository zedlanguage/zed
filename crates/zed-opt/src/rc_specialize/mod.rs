//! Polyvariant Perceus Ownership Specialization pass (`UMP-2`,
//! `design/05-compilation-and-runtime/10-unified-memory-plan.md` §4.2).
//!
//! When a callee `f` is invoked from both `Unique` (`rc == 1`) and `Dynamic`/`Shared`
//! call sites, monomorphic RC analysis must treat `f`'s parameter conservatively as
//! `Dynamic`. This pass clones `f` into bounded (`K_spec_rc = 4`) private specialized
//! variants `f_spec`, rewrites matching `Unique` call sites (and inductive self-recursive
//! calls when sound), checks profitability in `O(V + E)` batch passes with zero-bloat
//! rollback, and emits an independently verifiable [`RcSpecCert`] checked by
//! `zed_verify::verify_rc_spec_cert`.

#![forbid(unsafe_code)]

mod analyze;
mod clone;
mod profit;

use thiserror::Error;
use zed_ds::DenseMap;
use zed_intern::Interner;
use zed_verify::{RcSpecCert, RcSpecCertError, RcSpecCloneEntry, build_rc_spec_cert};
use zed_zir::{
    FuncId, ModuleRcPlan, RcPlanError, StaticCard, StaticMemoryPlan, ZirError, ZirModule,
    plan_module_rc, plan_static_memory, plan_static_memory_with_seeds, validate_module,
    verify_param_seeds_inductive,
};

use self::analyze::{SpecCandidate, discover_spec_candidates};
use self::clone::{clone_function_private, remap_self_recursive_calls, rewrite_call_sites};
use self::profit::count_func_elisions;

/// Default per-function polyvariant specialization cap (`K_spec_rc = 4`).
pub const DEFAULT_MAX_CLONES_PER_FUNC: usize = 4;

/// Default maximum RVSDG node count for a specialized callee function.
pub const DEFAULT_MAX_CALLEE_NODES: usize = 128;

/// Structured error taxonomy returned by [`specialize_rc_ownership`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RcSpecError {
    /// Input or output ZIR failed structural validation.
    #[error("invalid ZIR module during RC specialization: {0}")]
    InvalidZir(#[from] ZirError),
    /// Perceus RC planning or balance verification failed.
    #[error("RC planning failed during RC specialization: {0}")]
    InvalidRcPlan(#[from] RcPlanError),
    /// Building the [`RcSpecCert`] failed.
    #[error("RC specialization certificate construction failed: {0}")]
    Cert(#[from] RcSpecCertError),
}

/// Deterministic configuration for [`specialize_rc_ownership`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RcSpecConfig {
    /// Master enable flag (`false` leaves `module` untouched).
    pub enabled: bool,
    /// Maximum specialized clones permitted per base function (`K_spec_rc`).
    pub max_clones_per_func: usize,
    /// Maximum RVSDG node count for any cloned callee.
    pub max_callee_nodes: usize,
    /// Optional module-wide node growth cap (`None` => `max(512, 2 * |V|)`).
    pub max_module_growth: Option<usize>,
}

impl Default for RcSpecConfig {
    fn default() -> Self {
        Self::release()
    }
}

impl RcSpecConfig {
    /// Standard `MiddleEndLevel::Release` configuration (`K_spec_rc = 4`).
    #[must_use]
    pub const fn release() -> Self {
        Self {
            enabled: true,
            max_clones_per_func: DEFAULT_MAX_CLONES_PER_FUNC,
            max_callee_nodes: DEFAULT_MAX_CALLEE_NODES,
            max_module_growth: None,
        }
    }

    /// Disabled configuration (`Off` / `Debug`).
    #[must_use]
    pub const fn disabled() -> Self {
        Self {
            enabled: false,
            ..Self::release()
        }
    }

    pub(super) fn effective_module_budget(&self, node_count: usize) -> usize {
        self.max_module_growth
            .unwrap_or_else(|| node_count.saturating_mul(2).max(512))
    }
}

/// Summary counters emitted by [`specialize_rc_ownership`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RcSpecStats {
    /// Total specialized private function clones committed.
    pub functions_specialized: usize,
    /// Total direct caller sites rewritten to specialized clones.
    pub call_sites_rewritten: usize,
    /// Total self-recursive direct call sites remapped inside specialized clones.
    pub self_recursive_rewritten: usize,
    /// Net additional Perceus static elisions gained over the baseline module.
    pub elisions_gained: usize,
    /// Candidate clones rolled back atomically due to non-profitability or seed failure.
    pub rollbacks: usize,
    /// Candidates skipped to preserve `@cryptosafe` constant-time isolation.
    pub skipped_cryptosafe: usize,
    /// Candidates skipped due to `@memoized`, `tier_variants`, or `intrinsics` boundaries.
    pub skipped_memoized: usize,
    /// Candidates skipped due to `K_spec_rc`, callee size, or module growth budgets.
    pub skipped_budget: usize,
    /// Candidates skipped because no parameter had a `Unique`-benefiting site in the callee.
    pub skipped_unprofitable: usize,
}

/// Complete output of [`specialize_rc_ownership`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RcSpecResult {
    /// Validated post-specialization [`ZirModule`].
    pub module: ZirModule,
    /// Verified Perceus [`ModuleRcPlan`] for [`Self::module`].
    pub rc_plan: ModuleRcPlan,
    /// Verified [`StaticMemoryPlan`] for [`Self::module`].
    pub memory_plan: StaticMemoryPlan,
    /// Independently verifiable [`RcSpecCert`] binding `before -> module`.
    pub cert: RcSpecCert,
    /// Pass execution and negative-control statistics.
    pub stats: RcSpecStats,
}

struct AppliedClone {
    cand_idx: usize,
    entry: RcSpecCloneEntry,
    rewritten: usize,
    self_rec: usize,
}

struct BatchTrial {
    module: ZirModule,
    rc_plan: ModuleRcPlan,
    memory_plan: StaticMemoryPlan,
    seeds: DenseMap<FuncId, Vec<StaticCard>>,
    applied: Vec<AppliedClone>,
    failed_clones: usize,
}

fn run_batch_trial(
    base_module: &ZirModule,
    candidates: &[SpecCandidate],
    allow_self_rec: &[bool],
) -> Option<BatchTrial> {
    let mut trial = base_module.clone();
    let mut seeds: DenseMap<FuncId, Vec<StaticCard>> = DenseMap::default();
    let mut applied = Vec::with_capacity(candidates.len());
    let mut failed_clones = 0usize;

    // Phase 1: clone every candidate from untouched base bodies before any caller
    // rewrites mutate original functions, so cloning caller `f` after callee `g`
    // never bakes `Direct(g_spec)` into `f_spec`.
    let mut cloned = Vec::with_capacity(candidates.len());
    for (idx, cand) in candidates.iter().enumerate() {
        let Some((spec_fid, spec_body)) = clone_function_private(&mut trial, cand.base_func) else {
            failed_clones += 1;
            continue;
        };
        let self_rec = if allow_self_rec.get(idx).copied().unwrap_or(false) {
            remap_self_recursive_calls(&mut trial, spec_body, cand.base_func, spec_fid)
        } else {
            0
        };
        cloned.push((idx, spec_fid, self_rec));
    }
    if cloned.is_empty() {
        return None;
    }

    // Phase 2: rewrite certified original call sites now that all clones exist.
    for (idx, spec_fid, self_rec) in cloned {
        let cand = &candidates[idx];
        let rewritten = rewrite_call_sites(&mut trial, &cand.call_sites, cand.base_func, spec_fid);
        seeds.insert(spec_fid, cand.param_sig.clone());
        applied.push(AppliedClone {
            cand_idx: idx,
            entry: RcSpecCloneEntry {
                base_func: cand.base_func,
                spec_func: spec_fid,
                param_sig: cand.param_sig.clone(),
                self_recursive_remapped: self_rec > 0,
            },
            rewritten,
            self_rec,
        });
    }
    validate_module(&trial).ok()?;
    let rc_plan = plan_module_rc(&trial).ok()?;
    let memory_plan = plan_static_memory_with_seeds(&trial, &rc_plan, &seeds).ok()?;
    Some(BatchTrial {
        module: trial,
        rc_plan,
        memory_plan,
        seeds,
        applied,
        failed_clones,
    })
}

fn seed_preserved(plan: &StaticMemoryPlan, entry: &RcSpecCloneEntry) -> bool {
    let proved = plan
        .func_param_seeds
        .get(entry.spec_func)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    entry.param_sig.iter().enumerate().all(|(pi, &claimed)| {
        !claimed.is_unique() || proved.get(pi).copied().is_some_and(StaticCard::is_unique)
    })
}

fn clone_elision_gain(
    base_module: &ZirModule,
    base_plan: &StaticMemoryPlan,
    trial: &BatchTrial,
    entry: &RcSpecCloneEntry,
) -> usize {
    let base_el = base_module
        .funcs
        .get(entry.base_func)
        .map_or(0, |f| count_func_elisions(base_module, base_plan, f.body));
    let spec_el = trial.module.funcs.get(entry.spec_func).map_or(0, |f| {
        count_func_elisions(&trial.module, &trial.memory_plan, f.body)
    });
    spec_el.saturating_sub(base_el)
}

fn build_unchanged_result(
    module: &ZirModule,
    base_rc: ModuleRcPlan,
    base_plan: StaticMemoryPlan,
    interner: &Interner,
    stats: RcSpecStats,
) -> Result<RcSpecResult, RcSpecError> {
    let cert = build_rc_spec_cert(module, module, interner, Vec::new())?;
    Ok(RcSpecResult {
        module: module.clone(),
        rc_plan: base_rc,
        memory_plan: base_plan,
        cert,
        stats,
    })
}

/// Performs bounded (`K_spec_rc = 4`) polyvariant Perceus ownership specialization over
/// `module` in `O(V + E)` batch passes, rolling back atomically whenever a candidate fails
/// inductive uniqueness or profitability checks, and emitting a framed [`RcSpecCert`].
///
/// # Errors
/// Returns [`RcSpecError`] if `module` fails structural validation, RC planning, or
/// certificate construction.
pub fn specialize_rc_ownership(
    module: &ZirModule,
    interner: &Interner,
    cfg: &RcSpecConfig,
) -> Result<RcSpecResult, RcSpecError> {
    validate_module(module)?;
    let base_rc = plan_module_rc(module)?;
    let base_plan = plan_static_memory(module, &base_rc)?;

    if !cfg.enabled || cfg.max_clones_per_func == 0 || cfg.max_callee_nodes == 0 {
        return build_unchanged_result(
            module,
            base_rc,
            base_plan,
            interner,
            RcSpecStats::default(),
        );
    }

    let mut stats = RcSpecStats::default();
    let candidates = discover_spec_candidates(module, &base_rc, &base_plan, cfg, &mut stats);
    if candidates.is_empty() {
        return build_unchanged_result(module, base_rc, base_plan, interner, stats);
    }

    let mut allow_self_rec = vec![true; candidates.len()];
    let mut trial = match run_batch_trial(module, &candidates, &allow_self_rec) {
        Some(t) => t,
        None => {
            stats.rollbacks += candidates.len();
            return build_unchanged_result(module, base_rc, base_plan, interner, stats);
        }
    };

    // Pass 2 (at most once): retry any failed self-recursive clones without self-remap.
    let mut need_self_retry = false;
    for ac in &trial.applied {
        if ac.self_rec > 0 && !seed_preserved(&trial.memory_plan, &ac.entry) {
            allow_self_rec[ac.cand_idx] = false;
            need_self_retry = true;
        }
    }
    if need_self_retry && let Some(retried) = run_batch_trial(module, &candidates, &allow_self_rec)
    {
        trial = retried;
    }

    let final_opt = prune_unprofitable_clones(
        module,
        &base_plan,
        &candidates,
        &allow_self_rec,
        trial,
        &mut stats,
    );
    let Some(final_trial) = final_opt
        .filter(|ft| verify_param_seeds_inductive(&ft.module, &ft.rc_plan, &ft.seeds).is_ok())
    else {
        return build_unchanged_result(module, base_rc, base_plan, interner, stats);
    };

    let mut clones = Vec::with_capacity(final_trial.applied.len());
    for ac in &final_trial.applied {
        stats.functions_specialized += 1;
        stats.call_sites_rewritten += ac.rewritten;
        stats.self_recursive_rewritten += ac.self_rec;
        stats.elisions_gained += clone_elision_gain(module, &base_plan, &final_trial, &ac.entry);
        clones.push(ac.entry.clone());
    }

    let cert = build_rc_spec_cert(module, &final_trial.module, interner, clones)?;
    Ok(RcSpecResult {
        module: final_trial.module,
        rc_plan: final_trial.rc_plan,
        memory_plan: final_trial.memory_plan,
        cert,
        stats,
    })
}

fn prune_unprofitable_clones(
    module: &ZirModule,
    base_plan: &StaticMemoryPlan,
    candidates: &[SpecCandidate],
    allow_self_rec: &[bool],
    trial: BatchTrial,
    stats: &mut RcSpecStats,
) -> Option<BatchTrial> {
    let mut keep_cands = Vec::with_capacity(trial.applied.len());
    let mut keep_self = Vec::with_capacity(trial.applied.len());
    let mut all_kept = trial.failed_clones == 0;
    for ac in &trial.applied {
        let ok = seed_preserved(&trial.memory_plan, &ac.entry)
            && clone_elision_gain(module, base_plan, &trial, &ac.entry) > 0;
        if ok {
            keep_cands.push(candidates[ac.cand_idx].clone());
            keep_self.push(allow_self_rec[ac.cand_idx]);
        } else {
            all_kept = false;
        }
    }
    stats.rollbacks += candidates.len().saturating_sub(keep_cands.len());
    if keep_cands.is_empty() {
        None
    } else if all_kept {
        Some(trial)
    } else {
        run_batch_trial(module, &keep_cands, &keep_self)
    }
}
