//! Independent structural replay verifier for all 28 algebraic rewrite laws
//! (`AlgebraLawId` `1..=28`) in `zed-verify`.
//!
//! Strictly decoupled from `zed-opt`, `zed-domains`, `zed-check`, `zed-stage`,
//! and `zed-codegen`: every [`RewriteStep`] is verified by independently
//! checking `before`/`after` structural integrity, α-invariant BLAKE3 hashes,
//! matched-node bounds and coverage, mathematical/purity/float/port side
//! conditions, embedded Farkas [`LinearWitness`] obligations, and replaying the
//! single-step rewrite on `before` restricted strictly to `step.matched`.

mod btree_seq;
mod clone;
pub(crate) mod compact;
mod cryptosafe;
mod error;
mod group_a1;
mod group_a2;
mod group_b1;
mod group_b1_scan;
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
mod incremental;
mod incremental_commit;
mod incremental_edits;
mod incremental_extract;
mod incremental_hash;
mod incremental_validate;
pub(crate) mod index;
mod monoid;
mod purity_cache;
#[cfg(test)]
#[path = "../tests/support/r10_compact_audit_tests.rs"]
mod r10_compact_audit_tests;
#[cfg(test)]
mod r3_cov_domain_tests;
#[cfg(test)]
mod r3_cov_inc2_tests;
#[cfg(test)]
mod r3_cov_inc3_tests;
#[cfg(test)]
mod r3_cov_inc4_tests;
#[cfg(test)]
mod r3_cov_inc_tests;
#[cfg(test)]
mod r3_cov_laws2_tests;
#[cfg(test)]
mod r3_cov_laws3_tests;
#[cfg(test)]
mod r3_cov_laws4_tests;
#[cfg(test)]
mod r3_cov_laws5_tests;
#[cfg(test)]
mod r3_cov_laws6_tests;
#[cfg(test)]
mod r3_cov_laws7_tests;
#[cfg(test)]
mod r3_cov_laws_tests;

pub(crate) use self::incremental::IncrementalReplayState;
pub(crate) use self::monoid::{in_half_open_range_problem, nonzero_int_problem};
pub use error::{DEFAULT_MAX_UNFOLD_NODES, LawReplayContext, LawReplayError, PortCommutePolicy};

use zed_hash::{ContentAddress, FxHashMap, FxHashSet};
use zed_intern::Interner;
use zed_zir::{NodeId, RegionId, ZirError, ZirModule, alpha_hash_module, validate_module};

use crate::Grade;
use crate::cert::{AlgebraLawId, LinearWitness, RewriteStep, VerifyCert};
use crate::cert_validate::{validate_verify_cert, verify_linear_witness};
use crate::farkas::FarkasConclusion;
use crate::linear::LinearProblem;

use self::compact::compact_module;
use self::index::{ReplayBatch, ReplayIndex};

fn validate_and_hash(module: &ZirModule, interner: &Interner) -> Result<ContentAddress, ZirError> {
    validate_module(module)?;
    alpha_hash_module(module, interner)
}

fn check_after_unique_aliases(after: &ZirModule, step: usize) -> Result<(), LawReplayError> {
    let mut multi_unique = crate::fuse_check::find_multi_use_unique_values(after);
    multi_unique.sort_unstable();
    if let Some(&value) = multi_unique.first() {
        return Err(LawReplayError::ForgedUniqueAlias { step, value });
    }
    Ok(())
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
    cryptosafe::check_preserved_side_tables(before, after, 0)?;
    check_after_unique_aliases(after, 0)?;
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
    cryptosafe::check_preserved_side_tables(before, after, cert.steps.len())?;
    check_after_unique_aliases(after, cert.steps.len())?;
    if cert.steps.is_empty() {
        return Ok(Grade::Proved);
    }
    let mut state = IncrementalReplayState::new(before, before_hash, interner);
    for (idx, step) in cert.steps.iter().enumerate() {
        state.apply_law_step(step, idx, interner, ctx)?;
    }
    state.finish(cert.final_addr, cert.steps.len(), interner)?;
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
    if cert.steps.is_empty() {
        check_after_unique_aliases(initial, 0)?;
        return Ok(Grade::Proved);
    }
    let mut prev = initial;
    for (idx, (step, &after_state)) in cert.steps.iter().zip(states_after.iter()).enumerate() {
        let after_hash =
            validate_and_hash(after_state, interner).map_err(LawReplayError::InvalidAfterZir)?;
        if after_hash != step.after {
            return Err(LawReplayError::AfterHashMismatch { step: idx });
        }
        cryptosafe::check_preserved_side_tables(prev, after_state, idx)?;
        check_after_unique_aliases(after_state, idx)?;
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
    let Some((law, sides)) = step.justification.law_parts() else {
        return Err(LawReplayError::UnsupportedJustification {
            step: step_idx,
            rule: step.justification.rule(),
        });
    };
    validate_matched_nodes(before, &step.matched, step_idx)?;

    let idx = ReplayIndex::build(before);
    let mut working = before.clone();
    let (m_compact, m_nodes, m_ranks) = order_raw_matched(before, &step.matched);
    cryptosafe::reject_cryptosafe_matched(before, &m_compact, &m_nodes, step_idx, law)?;
    let mut batch = ReplayBatch::new(before, m_compact, m_nodes, m_ranks);
    dispatch_law(law, &mut working, &idx, interner, ctx, &mut batch);

    if let Some(uncovered) = batch.first_uncovered() {
        return Err(LawReplayError::SideConditionFailed {
            step: step_idx,
            law,
            node: uncovered,
        });
    }
    check_linear_obligations(step_idx, law, sides, &batch)?;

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
            law,
        });
    }
    Ok(compacted)
}

fn order_raw_matched(before: &ZirModule, matched: &[u32]) -> (Vec<u32>, Vec<NodeId>, Vec<usize>) {
    let mut want: FxHashMap<NodeId, usize> =
        FxHashMap::with_capacity_and_hasher(matched.len(), Default::default());
    for (idx, &id) in matched.iter().enumerate() {
        want.insert(NodeId(id), idx);
    }
    let mut ranks_by_pos: Vec<(u32, usize)> = vec![(u32::MAX, usize::MAX); matched.len()];
    let mut seen_regions: FxHashSet<RegionId> = FxHashSet::default();
    for &id in matched {
        let nid = NodeId(id);
        let Some(rid) = before.nodes.get(nid).map(|n| n.region) else {
            continue;
        };
        if !seen_regions.insert(rid) {
            continue;
        }
        if let Some(reg) = before.regions.get(rid) {
            for (pos, &rnid) in reg.nodes.iter().enumerate() {
                if let Some(&m_idx) = want.get(&rnid) {
                    ranks_by_pos[m_idx] = (rid.0, pos);
                }
            }
        }
    }
    let mut entries: Vec<(u32, usize, u32, NodeId)> = matched
        .iter()
        .enumerate()
        .map(|(i, &id)| (ranks_by_pos[i].0, ranks_by_pos[i].1, id, NodeId(id)))
        .collect();
    entries.sort_unstable_by_key(|&(rid_key, rank, id, _)| (rid_key, rank, id));
    let mut compact = Vec::with_capacity(entries.len());
    let mut nodes = Vec::with_capacity(entries.len());
    let mut ranks = Vec::with_capacity(entries.len());
    for (_, rank, id, nid) in entries {
        compact.push(id);
        nodes.push(nid);
        ranks.push(rank);
    }
    (compact, nodes, ranks)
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
    sides: &[LinearWitness],
    batch: &ReplayBatch,
) -> Result<(), LawReplayError> {
    let mut side_problems: FxHashSet<&LinearProblem> = FxHashSet::default();
    for lw in sides {
        let conclusion =
            verify_linear_witness(lw).map_err(|source| LawReplayError::InvalidLinearWitness {
                step: step_idx,
                source,
            })?;
        if conclusion != FarkasConclusion::EntailsGoal || !side_problems.insert(&lw.problem) {
            return Err(LawReplayError::LinearWitnessMismatch {
                step: step_idx,
                law,
            });
        }
    }
    if batch.required_linear.is_empty() {
        if !sides.is_empty() {
            return Err(LawReplayError::LinearWitnessMismatch {
                step: step_idx,
                law,
            });
        }
        return Ok(());
    }
    if sides.is_empty() {
        return Err(LawReplayError::MissingLinearWitness {
            step: step_idx,
            law,
        });
    }
    let req_set: FxHashSet<&LinearProblem> = batch.required_linear.iter().collect();
    if req_set != side_problems {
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
        L::LookupThroughGroup => group_d3::replay_lookup_through_group(module, idx, ctx, batch),
        L::OrderPreservingReindex => group_d4::replay_order_preserving_reindex(module, idx, batch),
        L::RankPassBijection => group_d4::replay_rank_pass_bijection(module, idx, batch),
        L::OrderReversalDualFold => {
            group_d4::replay_order_reversal_dual_fold(module, idx, ctx, batch);
        }
    }
}

#[cfg(test)]
mod p0_tests {
    use super::order_raw_matched;
    use zed_intern::Interner;
    use zed_num::Int;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, NodeId, ZirType};

    #[test]
    fn order_raw_matched_respects_reversed_region_node_order() -> Result<(), zed_zir::ZirError> {
        let mut interner = Interner::new();
        let sp = Span::synthetic();
        let f_int = EdgeFact::typed(ZirType::Int);
        let mut b = ModuleBuilder::new();
        let (fid, root, _) = b.begin_function(interner.intern("rev"), &[], true, sp)?;
        b.set_entry(fid);
        let (_, v0) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int.clone(), sp)?;
        let (_, _v1) = b.emit_const(root, ConstVal::Int(Int::from(1)), f_int.clone(), sp)?;
        let (_, _v2) = b.emit_const(root, ConstVal::Int(Int::from(2)), f_int, sp)?;
        b.set_region_results(root, &[v0])?;
        let mut m = b.finish();
        if let Some(reg) = m.regions.get_mut(root) {
            reg.nodes.reverse();
        }
        let (compact, nodes, ranks) = order_raw_matched(&m, &[0, 1, 2]);
        assert_eq!(compact, vec![2, 1, 0]);
        assert_eq!(nodes, vec![NodeId(2), NodeId(1), NodeId(0)]);
        assert_eq!(ranks, vec![0, 1, 2]);
        Ok(())
    }
}
