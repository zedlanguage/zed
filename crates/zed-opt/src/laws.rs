//! Complete 28-law algebraic RVSDG rewrite engine with self-contained
//! [`zed_verify::VerifyCert`] emission (`design/03-01 §1.6`, `design/03-02 §2.6`,
//! `design/05-03`).
//!
//! Every pass is strictly iterative, runs in `O(V + E)` per sweep with explicit
//! deterministic pass and rewrite budgets, enforces all mandatory mathematical,
//! IEEE-754, purity, bubbling-boundary, port-barrier, and `--debug` side
//! conditions, preserves `validate_module`, and emits a contiguous BLAKE3
//! [`VerifyCert`] accepted by [`zed_verify::validate_verify_cert`].

pub(crate) mod clone;
pub(crate) mod compact;
mod compact_plans;
mod group_a1;
mod group_a2;
mod group_a3;
mod group_b1;
mod group_b1_scan;
mod group_b2;
mod group_c1;
mod group_c1b;
mod group_c2;
mod group_d1;
mod group_d1b;
mod group_d2;
mod group_d2_port;
mod group_d3;
mod group_d3_group;
mod group_d4;
mod group_d4b;
pub(crate) mod guards;
pub(crate) mod index;
pub(crate) mod linear;
pub(crate) mod purity_cache;

use std::collections::BTreeMap;

use zed_hash::ContentAddress;
use zed_intern::{Interner, SymId};
use zed_verify::{
    AlgebraLawId, LinearWitness, RewriteStep as VerifyRewriteStep, StepJustification, VerifyCert,
    validate_verify_cert,
};
use zed_zir::{ZirModule, alpha_hash_module, validate_module};

use crate::OptError;
use crate::fold_plan::Determinism;

use self::compact::compact_module;
use self::index::{ModuleIndex, RewriteBatch};
use self::linear::law_may_apply;

/// Bitmask enabling all 28 algebraic laws (`bits 0..28`).
pub const ALL_LAWS_MASK: u32 = (1u32 << 28) - 1;

/// Optimization level governing the `--debug` location-preservation filter (`design/05-03 §8`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum OptLevel {
    /// Full release algebraic optimization (`OptLevel::Release`).
    #[default]
    Release,
    /// Debug / fast-compile mode (`--debug`): suppresses rewrites that merge
    /// distinct source spans, drop named bindings early, or reorder observable steps.
    Fast,
}

/// Declared commutativity contract for a named port (`design/03-01 §1.6` Law 23).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum PortCommutativity {
    /// Operations on this port never commute (default).
    #[default]
    None,
    /// All independent operations on this port commute freely.
    All,
    /// Independent operations commute outside folds/fixpoints and must NEVER be CSEd.
    Interchangeable,
    /// Operations commute only when statically proved to touch distinct keys (`k1 != k2`).
    DistinctKeys,
    /// Operations commute only when statically proved to touch disjoint keypaths.
    Keypath,
}

/// Deterministic configuration for the 28-law algebraic rewrite engine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LawConfig {
    /// Optimization level (`Release` vs `Fast` / `--debug`).
    pub opt_level: OptLevel,
    /// Numerical determinism policy (defaults to strict `Determinism::BitIdentical`).
    pub determinism: Determinism,
    /// Maximum outer fixpoint rounds (`0` performs no rewrites).
    pub max_passes: usize,
    /// Global hard cap on total law applications across all passes.
    pub max_rewrites: usize,
    /// Maximum body node count eligible for one-step `Theta` unfolding (Law 12).
    pub max_unfold_nodes: usize,
    /// Bitmask over laws `1..=28` (bit `n - 1` enables law `n`).
    pub enabled_mask: u32,
    /// Per-port commutativity declarations consulted by Law 23 (`PortCommutationBarrier`).
    pub port_commutativity: BTreeMap<SymId, PortCommutativity>,
    /// Interned symbol used when Law 19 synthesizes `#notFound` for empty lookups.
    pub not_found_atom: Option<SymId>,
    /// When `true` under `OptLevel::Fast`, dead nodes with non-empty spans are retained.
    pub preserve_debug_bindings: bool,
}

impl Default for LawConfig {
    fn default() -> Self {
        Self {
            opt_level: OptLevel::Release,
            determinism: Determinism::BitIdentical,
            max_passes: 8,
            max_rewrites: 16_384,
            max_unfold_nodes: 16,
            enabled_mask: ALL_LAWS_MASK,
            port_commutativity: BTreeMap::new(),
            not_found_atom: None,
            preserve_debug_bindings: true,
        }
    }
}

impl LawConfig {
    /// Returns a configuration with all 28 laws enabled at `OptLevel::Release`.
    #[must_use]
    pub fn release() -> Self {
        Self::default()
    }

    /// Returns a `--debug` (`OptLevel::Fast`) configuration enforcing §8 location preservation.
    #[must_use]
    pub fn debug_fast() -> Self {
        Self {
            opt_level: OptLevel::Fast,
            ..Self::default()
        }
    }

    /// Returns `true` when `law` is enabled in `enabled_mask`.
    #[must_use]
    pub const fn is_enabled(&self, law: AlgebraLawId) -> bool {
        (self.enabled_mask & (1u32 << (law.number() - 1))) != 0
    }

    /// Returns a copy of this config enabling only `law` for a single pass.
    #[must_use]
    pub fn only_law(&self, law: AlgebraLawId) -> Self {
        let mut copy = self.clone();
        copy.enabled_mask = 1u32 << (law.number() - 1);
        copy.max_passes = 1;
        copy
    }

    /// Looks up the declared commutativity policy for `port`.
    #[must_use]
    pub fn port_policy(&self, port: SymId) -> PortCommutativity {
        self.port_commutativity
            .get(&port)
            .copied()
            .unwrap_or(PortCommutativity::None)
    }
}

/// Machine-readable witness summary attached to a single law application for
/// downstream structural replay (`R3-03b2/law-replay`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LawWitnessDetail {
    /// Direct value substitution (`old_node -> existing_value`).
    Substitute {
        /// Node rewritten or eliminated.
        node: u32,
        /// Replacement value identifier prior to compaction.
        replacement: u32,
    },
    /// Producer-consumer fusion replacing `outer` (and optionally `inner`).
    Fuse {
        /// Outer consumer node ID.
        outer: u32,
        /// Inner producer node ID.
        inner: u32,
    },
    /// Structural distribution or pushdown across a combinator.
    Distribute {
        /// Root rewritten node ID.
        root: u32,
        /// Child combinator node ID.
        child: u32,
    },
    /// Dead pure node elimination.
    Prune {
        /// Eliminated dead node ID.
        node: u32,
    },
    /// Control-flow unfolding, inlining, or commuting rewrite.
    ControlRewrite {
        /// Control or context node ID.
        node: u32,
        /// Secondary related node ID (if any).
        partner: Option<u32>,
    },
    /// Verified port commutation swap under an explicit barrier policy.
    PortCommute {
        /// First port call node ID.
        first: u32,
        /// Second port call node ID.
        second: u32,
        /// Commutativity policy justifying the swap.
        policy: PortCommutativity,
    },
}

/// Detailed witness record emitted for each individual law application.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LawWitness {
    /// Catalog law applied.
    pub law: AlgebraLawId,
    /// Structural detail consumed by downstream replay verifiers.
    pub detail: LawWitnessDetail,
    /// Optional exact Farkas linear proof backing a side condition.
    pub linear: Option<LinearWitness>,
}

/// Summary counters for an optimization run.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LawStats {
    /// Number of outer fixpoint rounds executed.
    pub passes_run: usize,
    /// Total individual law applications performed.
    pub rewrites_applied: usize,
    /// Number of distinct [`VerifyCert`] steps recorded.
    pub cert_steps: usize,
    /// `true` iff the pass terminated because `max_rewrites` was reached.
    pub budget_exhausted: bool,
    /// Per-law application count indexed by `law.number() - 1`.
    pub per_law: [u32; 28],
}

/// Output of [`optimize_laws`] or [`apply_law`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LawPassResult {
    /// Validated rewritten RVSDG module.
    pub module: ZirModule,
    /// Self-contained contiguous BLAKE3 rewrite certificate accepted by `zed-verify`.
    pub cert: VerifyCert,
    /// Per-application structural witness records for independent law replay.
    pub witnesses: Vec<LawWitness>,
    /// Execution statistics and per-law fire counts.
    pub stats: LawStats,
}

const LAW_SCHEDULE: [AlgebraLawId; 28] = [
    AlgebraLawId::IdentityReindex,
    AlgebraLawId::RankPassBijection,
    AlgebraLawId::FamReindexFusion,
    AlgebraLawId::ReindexFusion,
    AlgebraLawId::DiscardIdentityFusion,
    AlgebraLawId::DiscardFamFusion,
    AlgebraLawId::DiscardReindexCommutation,
    AlgebraLawId::DisjointUnionDistribution,
    AlgebraLawId::EmptySingletonFam,
    AlgebraLawId::LookupThroughFam,
    AlgebraLawId::LookupThroughGroup,
    AlgebraLawId::JoinEquivalence,
    AlgebraLawId::PredicatePushdown,
    AlgebraLawId::OrderPreservingReindex,
    AlgebraLawId::OrderReversalDualFold,
    AlgebraLawId::EmptyFold,
    AlgebraLawId::SingletonFold,
    AlgebraLawId::FoldDisjointUnion,
    AlgebraLawId::MapReduceFusion,
    AlgebraLawId::FailureBubbling,
    AlgebraLawId::ElseRecovery,
    AlgebraLawId::ConditionalCommuting,
    AlgebraLawId::FixUnfolding,
    AlgebraLawId::FixFusion,
    AlgebraLawId::GenUnfoldingPeel,
    AlgebraLawId::GenKeyOnlySplit,
    AlgebraLawId::PortCommutationBarrier,
    AlgebraLawId::DeadPruning,
];

/// Runs the bounded deterministic 28-law algebraic rewrite fixpoint over `module`
/// and returns the rewritten module together with a validated [`VerifyCert`].
///
/// # Errors
/// Returns [`OptError::InvalidZir`] if `module` (or any rewritten graph) fails
/// [`validate_module`], or [`OptError::InvalidCert`] if certificate checks fail.
pub fn optimize_laws(
    module: &ZirModule,
    interner: &Interner,
    config: &LawConfig,
) -> Result<LawPassResult, OptError> {
    validate_module(module)?;
    let initial = alpha_hash_module(module, interner)?;
    let mut current = module.clone();
    let mut cursor = initial;
    let mut steps = Vec::new();
    let mut witnesses = Vec::new();
    let mut stats = LawStats::default();
    let mut remaining_budget = config.max_rewrites;

    for _ in 0..config.max_passes {
        if remaining_budget == 0 {
            stats.budget_exhausted = true;
            break;
        }
        stats.passes_run += 1;
        let mut round_changed = false;
        let mut idx = ModuleIndex::build(&current);
        for &law in &LAW_SCHEDULE {
            if !config.is_enabled(law) || !law_may_apply(law, &idx) {
                continue;
            }
            if remaining_budget == 0 {
                stats.budget_exhausted = true;
                break;
            }
            if run_single_law(
                &mut current,
                &mut idx,
                interner,
                law,
                config,
                &mut remaining_budget,
                &mut cursor,
                &mut steps,
                &mut witnesses,
                &mut stats,
            )? {
                round_changed = true;
            }
        }
        if !round_changed {
            break;
        }
    }
    if remaining_budget == 0 && stats.rewrites_applied > 0 {
        stats.budget_exhausted = true;
    }

    let cert = VerifyCert {
        initial,
        final_addr: cursor,
        steps,
    };
    validate_verify_cert(&cert)?;
    stats.cert_steps = cert.steps.len();
    Ok(LawPassResult {
        module: current,
        cert,
        witnesses,
        stats,
    })
}

/// Runs a single pass of one specific [`AlgebraLawId`] over `module`.
///
/// # Errors
/// Returns [`OptError::InvalidZir`] or [`OptError::InvalidCert`] on invalid IR or certificate.
pub fn apply_law(
    module: &ZirModule,
    interner: &Interner,
    law: AlgebraLawId,
    config: &LawConfig,
) -> Result<LawPassResult, OptError> {
    optimize_laws(module, interner, &config.only_law(law))
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-law pass orchestration threads immutable context and mutable accumulators"
)]
fn run_single_law(
    module: &mut ZirModule,
    idx: &mut ModuleIndex,
    interner: &Interner,
    law: AlgebraLawId,
    config: &LawConfig,
    remaining_budget: &mut usize,
    cursor: &mut ContentAddress,
    steps: &mut Vec<VerifyRewriteStep>,
    witnesses: &mut Vec<LawWitness>,
    stats: &mut LawStats,
) -> Result<bool, OptError> {
    let mut any_changed = false;
    loop {
        let mut batch = RewriteBatch::new(module, *remaining_budget);
        dispatch_law(law, module, idx, interner, config, &mut batch);
        if batch.budget_hit {
            stats.budget_exhausted = true;
        }
        if batch.matched.is_empty() {
            return Ok(any_changed);
        }
        let deferred = batch.deferred_linear;
        let applied = batch.witnesses.len();
        *remaining_budget = batch.remaining_budget;
        let compacted = compact_module(module, &mut batch)?;
        validate_module(&compacted)?;
        let after = alpha_hash_module(&compacted, interner)?;

        batch.matched.sort_unstable();
        batch.matched.dedup();
        steps.push(VerifyRewriteStep {
            before: *cursor,
            after,
            matched: batch.matched,
            justification: StepJustification::Law {
                law,
                side: batch.side_witness,
            },
        });
        *cursor = after;
        *module = compacted;
        *idx = ModuleIndex::build(module);
        witnesses.extend(batch.witnesses);
        stats.rewrites_applied += applied;
        let slot = usize::from(law.number() - 1);
        stats.per_law[slot] =
            stats.per_law[slot].saturating_add(u32::try_from(applied).unwrap_or(u32::MAX));
        any_changed = true;
        if !deferred || *remaining_budget == 0 {
            return Ok(true);
        }
    }
}

fn dispatch_law(
    law: AlgebraLawId,
    module: &mut ZirModule,
    idx: &ModuleIndex,
    interner: &Interner,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    use AlgebraLawId as L;
    match law {
        L::IdentityReindex => group_a1::apply_identity_reindex(module, idx, config, batch),
        L::ReindexFusion => group_a1::apply_reindex_fusion(module, idx, interner, config, batch),
        L::FamReindexFusion => group_a1::apply_fam_reindex_fusion(module, idx, config, batch),
        L::DiscardIdentityFusion => {
            group_a2::apply_discard_identity_fusion(module, idx, config, batch);
        }
        L::DiscardReindexCommutation => {
            group_a2::apply_discard_reindex_commutation(module, idx, config, batch);
        }
        L::DisjointUnionDistribution => {
            group_a3::apply_disjoint_union_distribution(module, idx, config, batch);
        }
        L::EmptyFold => group_b1::apply_empty_fold(module, idx, config, batch),
        L::SingletonFold => group_b1::apply_singleton_fold(module, idx, config, batch),
        L::FoldDisjointUnion => group_b1::apply_fold_disjoint_union(module, idx, config, batch),
        L::MapReduceFusion => group_b2::apply_map_reduce_fusion(module, idx, config, batch),
        L::DeadPruning => group_b2::apply_dead_pruning(module, idx, config, batch),
        L::FixUnfolding => group_c1::apply_fix_unfolding(module, idx, config, batch),
        L::FixFusion => group_c1::apply_fix_fusion(module, idx, config, batch),
        L::GenUnfoldingPeel => group_c1b::apply_gen_unfolding_peel(module, idx, config, batch),
        L::GenKeyOnlySplit => group_c1b::apply_gen_key_only_split(module, idx, config, batch),
        L::FailureBubbling => group_c2::apply_failure_bubbling(module, idx, config, batch),
        L::ElseRecovery => group_c2::apply_else_recovery(module, idx, config, batch),
        L::ConditionalCommuting => {
            group_c2::apply_conditional_commuting(module, idx, config, batch)
        }
        L::EmptySingletonFam => group_d1::apply_empty_singleton_fam(module, idx, config, batch),
        L::DiscardFamFusion => group_d1::apply_discard_fam_fusion(module, idx, config, batch),
        L::JoinEquivalence => group_d1b::apply_join_equivalence(module, idx, config, batch),
        L::PredicatePushdown => group_d2::apply_predicate_pushdown(module, idx, config, batch),
        L::PortCommutationBarrier => {
            group_d2_port::apply_port_commutation_barrier(module, idx, config, batch);
        }
        L::LookupThroughFam => group_d3::apply_lookup_through_fam(module, idx, config, batch),
        L::LookupThroughGroup => {
            group_d3_group::apply_lookup_through_group(module, idx, config, batch);
        }
        L::OrderPreservingReindex => {
            group_d4::apply_order_preserving_reindex(module, idx, config, batch);
        }
        L::RankPassBijection => group_d4::apply_rank_pass_bijection(module, idx, config, batch),
        L::OrderReversalDualFold => {
            group_d4b::apply_order_reversal_dual_fold(module, idx, config, batch);
        }
    }
}
