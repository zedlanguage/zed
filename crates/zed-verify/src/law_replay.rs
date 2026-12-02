//! Independent structural replay verifier for all 28 algebraic rewrite laws
//! (`AlgebraLawId` `1..=28`) in `zed-verify`.
//!
//! Strictly decoupled from `zed-opt`, `zed-domains`, `zed-check`, `zed-stage`,
//! and `zed-codegen`: every [`RewriteStep`] is verified by independently
//! checking `before`/`after` structural integrity, α-invariant BLAKE3 hashes,
//! matched-node bounds and coverage, mathematical/purity/float/port side
//! conditions, embedded Farkas [`LinearWitness`] obligations, and replaying the
//! single-step rewrite on `before` restricted strictly to `step.matched`.

mod clone;
mod compact;
mod error;
mod group_a1;
mod group_a2;
mod group_b1;
mod group_b2;
mod group_c1;
mod group_c2;
mod group_c3;
mod group_d1;
mod group_d1b;
mod group_d2;
mod group_d3;
mod group_d4;
mod guards;
mod index;
mod monoid;

pub use error::{DEFAULT_MAX_UNFOLD_NODES, LawReplayContext, LawReplayError, PortCommutePolicy};

use zed_hash::ContentAddress;
use zed_intern::Interner;
use zed_zir::{ZirError, ZirModule, alpha_hash_module, validate_module};

use crate::Grade;
use crate::cert::{AlgebraLawId, LinearWitness, RewriteStep, StepJustification, VerifyCert};
use crate::cert_validate::{validate_verify_cert, verify_linear_witness};
use crate::farkas::FarkasConclusion;

use self::compact::compact_module;
use self::index::{ReplayBatch, ReplayIndex};

fn validate_and_hash(module: &ZirModule, interner: &Interner) -> Result<ContentAddress, ZirError> {
    validate_module(module)?;
    alpha_hash_module(module, interner)
}

/// Independently validates and replays a single algebraic law [`RewriteStep`]
/// from `before` to `after` restricted strictly to `step.matched`.
///
/// # Errors
/// Returns [`LawReplayError`] if structural validation, hashes, matched nodes,
/// side conditions, linear witnesses, or replayed output hashes fail.
pub fn replay_law_step(
    before: &ZirModule,
    after: &ZirModule,
    step: &RewriteStep,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> Result<Grade, LawReplayError> {
    let before_hash =
        validate_and_hash(before, interner).map_err(LawReplayError::InvalidBeforeZir)?;
    let after_hash = validate_and_hash(after, interner).map_err(LawReplayError::InvalidAfterZir)?;
    if before_hash != step.before {
        return Err(LawReplayError::BeforeHashMismatch { step: 0 });
    }
    if after_hash != step.after {
        return Err(LawReplayError::AfterHashMismatch { step: 0 });
    }
    let _ = replay_step_inner(before, step, 0, interner, ctx)?;
    Ok(Grade::Proved)
}

/// Independently validates and replays an entire multi-step algebraic
/// [`VerifyCert`] directly from `before` to `after` without intermediate
/// [`ZirModule`] snapshots.
///
/// # Errors
/// Returns [`LawReplayError`] on any certificate, ZIR, side-condition, linear
/// witness, or replay hash mismatch.
pub fn replay_law_cert(
    before: &ZirModule,
    after: &ZirModule,
    cert: &VerifyCert,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> Result<Grade, LawReplayError> {
    validate_verify_cert(cert)?;
    let before_hash =
        validate_and_hash(before, interner).map_err(LawReplayError::InvalidBeforeZir)?;
    let after_hash = validate_and_hash(after, interner).map_err(LawReplayError::InvalidAfterZir)?;
    if before_hash != cert.initial {
        return Err(LawReplayError::BeforeHashMismatch { step: 0 });
    }
    if after_hash != cert.final_addr {
        return Err(LawReplayError::AfterHashMismatch {
            step: cert.steps.len(),
        });
    }
    let mut current: Option<ZirModule> = None;
    for (idx, step) in cert.steps.iter().enumerate() {
        let state_before = current.as_ref().unwrap_or(before);
        let next = replay_step_inner(state_before, step, idx, interner, ctx)?;
        current = Some(next);
    }
    Ok(Grade::Proved)
}

/// Independently validates and replays a [`VerifyCert`] when explicit
/// intermediate post-step [`ZirModule`] snapshots are provided.
///
/// # Errors
/// Returns [`LawReplayError`] if the trace length, snapshots, hashes, side
/// conditions, linear witnesses, or replayed graphs disagree.
pub fn replay_law_trace(
    initial: &ZirModule,
    states_after: &[&ZirModule],
    cert: &VerifyCert,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> Result<Grade, LawReplayError> {
    validate_verify_cert(cert)?;
    if states_after.len() != cert.steps.len() {
        return Err(LawReplayError::TraceLengthMismatch {
            expected: cert.steps.len(),
            found: states_after.len(),
        });
    }
    let init_hash =
        validate_and_hash(initial, interner).map_err(LawReplayError::InvalidBeforeZir)?;
    if init_hash != cert.initial {
        return Err(LawReplayError::BeforeHashMismatch { step: 0 });
    }
    let mut prev = initial;
    for (idx, (step, &after_state)) in cert.steps.iter().zip(states_after.iter()).enumerate() {
        let after_hash =
            validate_and_hash(after_state, interner).map_err(LawReplayError::InvalidAfterZir)?;
        if after_hash != step.after {
            return Err(LawReplayError::AfterHashMismatch { step: idx });
        }
        let _ = replay_step_inner(prev, step, idx, interner, ctx)?;
        prev = after_state;
    }
    Ok(Grade::Proved)
}

pub(crate) fn replay_step_inner(
    before: &ZirModule,
    step: &RewriteStep,
    step_idx: usize,
    interner: &Interner,
    ctx: &LawReplayContext,
) -> Result<ZirModule, LawReplayError> {
    let StepJustification::Law { law, side } = &step.justification else {
        return Err(LawReplayError::UnsupportedJustification {
            step: step_idx,
            rule: step.justification.rule(),
        });
    };
    validate_matched_nodes(before, &step.matched, step_idx)?;
    let side_conclusion = match side {
        Some(lw) => Some(verify_linear_witness(lw).map_err(|source| {
            LawReplayError::InvalidLinearWitness {
                step: step_idx,
                source,
            }
        })?),
        None => None,
    };

    let idx = ReplayIndex::build(before);
    let mut working = before.clone();
    let mut batch = ReplayBatch::new(before, &step.matched);
    dispatch_law(*law, &mut working, &idx, interner, ctx, &mut batch);

    if let Some(uncovered) = batch.first_uncovered(&step.matched) {
        return Err(LawReplayError::SideConditionFailed {
            step: step_idx,
            law: *law,
            node: uncovered,
        });
    }
    check_linear_obligations(step_idx, *law, side.as_ref(), side_conclusion, &batch)?;

    let compacted = compact_module(&mut working, &mut batch);
    let replayed_hash = match validate_and_hash(&compacted, interner) {
        Ok(hash) => hash,
        Err(source) => {
            return Err(LawReplayError::InvalidReplayedZir {
                step: step_idx,
                source,
            });
        }
    };
    if replayed_hash != step.after {
        return Err(LawReplayError::ReplayHashMismatch {
            step: step_idx,
            law: *law,
        });
    }
    Ok(compacted)
}

fn validate_matched_nodes(
    before: &ZirModule,
    matched: &[u32],
    step_idx: usize,
) -> Result<(), LawReplayError> {
    if matched.is_empty() {
        return Err(LawReplayError::EmptyMatchedNodes { step: step_idx });
    }
    if !matched.windows(2).all(|w| w[0] < w[1]) {
        return Err(LawReplayError::UnsortedMatchedNodes { step: step_idx });
    }
    let node_count = before.nodes.len();
    for &node in matched {
        if (node as usize) >= node_count {
            return Err(LawReplayError::MatchedNodeOutOfBounds {
                step: step_idx,
                node,
                node_count,
            });
        }
    }
    Ok(())
}

fn check_linear_obligations(
    step_idx: usize,
    law: AlgebraLawId,
    side: Option<&LinearWitness>,
    conclusion: Option<FarkasConclusion>,
    batch: &ReplayBatch,
) -> Result<(), LawReplayError> {
    if batch.required_linear.is_empty() {
        return Ok(());
    }
    let Some(lw) = side else {
        return Err(LawReplayError::MissingLinearWitness {
            step: step_idx,
            law,
        });
    };
    let matches_obligation = conclusion == Some(FarkasConclusion::EntailsGoal)
        && batch.required_linear.iter().any(|req| req == &lw.problem);
    if !matches_obligation {
        return Err(LawReplayError::LinearWitnessMismatch {
            step: step_idx,
            law,
        });
    }
    Ok(())
}

fn dispatch_law(
    law: AlgebraLawId,
    module: &mut ZirModule,
    idx: &ReplayIndex,
    interner: &Interner,
    ctx: &LawReplayContext,
    batch: &mut ReplayBatch,
) {
    use AlgebraLawId as L;
    match law {
        L::IdentityReindex => group_a1::replay_identity_reindex(module, idx, batch),
        L::ReindexFusion => group_a1::replay_reindex_fusion(module, idx, interner, batch),
        L::FamReindexFusion => group_a1::replay_fam_reindex_fusion(module, idx, batch),
        L::DiscardIdentityFusion => group_a2::replay_discard_identity_fusion(module, idx, batch),
        L::DiscardReindexCommutation => {
            group_a2::replay_discard_reindex_commutation(module, idx, batch);
        }
        L::DisjointUnionDistribution => {
            group_a2::replay_disjoint_union_distribution(module, idx, batch);
        }
        L::EmptyFold => group_b1::replay_empty_fold(module, idx, batch),
        L::SingletonFold => group_b1::replay_singleton_fold(module, idx, batch),
        L::FoldDisjointUnion => group_b1::replay_fold_disjoint_union(module, idx, ctx, batch),
        L::MapReduceFusion => group_b2::replay_map_reduce_fusion(module, idx, batch),
        L::DeadPruning => group_b2::replay_dead_pruning(module, idx, batch),
        L::FixUnfolding => group_c1::replay_fix_unfolding(module, idx, ctx, batch),
        L::FixFusion => group_c1::replay_fix_fusion(module, idx, batch),
        L::GenUnfoldingPeel => group_c2::replay_gen_unfolding_peel(module, idx, batch),
        L::GenKeyOnlySplit => group_c2::replay_gen_key_only_split(module, idx, batch),
        L::FailureBubbling => group_c3::replay_failure_bubbling(module, idx, batch),
        L::ElseRecovery => group_c3::replay_else_recovery(module, idx, batch),
        L::ConditionalCommuting => group_c3::replay_conditional_commuting(module, idx, batch),
        L::EmptySingletonFam => group_d1::replay_empty_singleton_fam(module, idx, ctx, batch),
        L::DiscardFamFusion => group_d1::replay_discard_fam_fusion(module, idx, batch),
        L::JoinEquivalence => group_d1b::replay_join_equivalence(module, idx, batch),
        L::PredicatePushdown => group_d2::replay_predicate_pushdown(module, idx, batch),
        L::PortCommutationBarrier => {
            group_d2::replay_port_commutation_barrier(module, idx, ctx, batch);
        }
        L::LookupThroughFam => group_d3::replay_lookup_through_fam(module, idx, batch),
        L::LookupThroughGroup => group_d3::replay_lookup_through_group(module, idx, batch),
        L::OrderPreservingReindex => group_d4::replay_order_preserving_reindex(module, idx, batch),
        L::RankPassBijection => group_d4::replay_rank_pass_bijection(module, idx, batch),
        L::OrderReversalDualFold => {
            group_d4::replay_order_reversal_dual_fold(module, idx, ctx, batch);
        }
    }
}
