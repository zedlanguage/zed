//! Independent SCC termination, loop/combinator, explicit `@measure`, and
//! whole-SCC `@preallocated` static-bytes checker.

use zed_hash::{Digest, FastHashSet};
use zed_num::Int;

use crate::Grade;
use crate::termination::{
    AffineMeasure, CombinatorSiteWitness, FixHeightWitness, LoopWitnessKind, MeasureCallWitness,
    NumericEdgeWitness, SlotNumericWitness, TermEdgeOrigin, TermSizeRel, TerminationMemberSpec,
    TerminationProofWitness, TerminationSccCert, TerminationVerifyError, VerifiedTerminationReport,
};
use crate::termination_lex::{verify_acyclic, verify_lexicographic_rank};
use crate::termination_linear::{
    check_affine_measure, verify_measure_decrease_witness, verify_measure_floor_witness,
    verify_strict_numeric_edge_witness,
};

/// Verifies every structural, termination, and `@preallocated` obligation on `scc`.
pub(crate) fn verify_scc_obligations(
    scc: &TerminationSccCert,
    digest: Digest,
) -> Result<VerifiedTerminationReport, TerminationVerifyError> {
    check_members_and_edges(scc)?;
    let (grade, verified_always_ends) = verify_proof_obligation(scc)?;
    let (verified_preallocated, verified_static_bytes) = verify_memory_obligation(scc)?;

    Ok(VerifiedTerminationReport {
        scc_id: scc.scc_id,
        member_count: scc.members.len(),
        call_edge_count: scc.call_edges.len(),
        grade,
        verified_always_ends,
        verified_preallocated,
        verified_static_bytes,
        digest,
    })
}

fn verify_proof_obligation(
    scc: &TerminationSccCert,
) -> Result<(Grade, bool), TerminationVerifyError> {
    check_total_member_prerequisites(&scc.members)?;
    match &scc.proof {
        TerminationProofWitness::FuelBounded { fuel, exhaust_atom } => {
            if *fuel == 0 {
                return Err(TerminationVerifyError::ZeroFuelBound);
            }
            if exhaust_atom.is_empty() {
                return Err(TerminationVerifyError::EmptyExhaustAtom);
            }
            return Ok((Grade::Checked, false));
        }
        TerminationProofWitness::Acyclic => verify_acyclic(scc)?,
        TerminationProofWitness::FiniteCombinator { sites } => {
            verify_acyclic(scc)?;
            verify_finite_combinators(sites)?;
        }
        TerminationProofWitness::BoundedLoop { loops } => {
            verify_acyclic(scc)?;
            verify_bounded_loops(loops)?;
        }
        TerminationProofWitness::RecursiveWithLoops {
            recursion,
            embedded_loops,
        } => {
            verify_recursive_base_proof(scc, recursion)?;
            verify_bounded_loops(embedded_loops)?;
        }
        other => verify_recursive_base_proof(scc, other)?,
    }
    Ok((Grade::Proved, true))
}

fn verify_recursive_base_proof(
    scc: &TerminationSccCert,
    proof: &TerminationProofWitness,
) -> Result<(), TerminationVerifyError> {
    match proof {
        TerminationProofWitness::StructuralDescent { member_param } => {
            verify_structural_descent(scc, *member_param)
        }
        TerminationProofWitness::NumericDescent {
            member_param,
            lower_bound,
        } => verify_numeric_descent(scc, *member_param, lower_bound),
        TerminationProofWitness::LexicographicRank { levels } => {
            verify_lexicographic_rank(scc, levels)
        }
        TerminationProofWitness::ExplicitMeasure {
            member_measures,
            call_witnesses,
        } => verify_explicit_measure(scc, member_measures, call_witnesses),
        _ => Err(TerminationVerifyError::InvalidRecursiveWithLoopsBase),
    }
}

fn check_members_and_edges(scc: &TerminationSccCert) -> Result<(), TerminationVerifyError> {
    if scc.members.is_empty() {
        return Err(TerminationVerifyError::EmptyScc { scc_id: scc.scc_id });
    }
    let mut seen_names: FastHashSet<&str> = FastHashSet::default();
    for (idx, m) in scc.members.iter().enumerate() {
        if m.name.is_empty() || !seen_names.insert(m.name.as_str()) {
            return Err(TerminationVerifyError::InvalidMemberName {
                name: m.name.clone(),
            });
        }
        if m.own_frame_bytes == 0 {
            return Err(TerminationVerifyError::ZeroFrameBytes { member_idx: idx });
        }
    }
    let member_count = scc.members.len();
    for (edge_idx, edge) in scc.call_edges.iter().enumerate() {
        let u = edge.caller as usize;
        let v = edge.callee as usize;
        if u >= member_count || v >= member_count {
            return Err(TerminationVerifyError::InvalidMemberIndex {
                edge_idx,
                caller: edge.caller,
                callee: edge.callee,
            });
        }
        check_size_edges(
            &edge.edges,
            u,
            scc.members[u].param_count,
            v,
            scc.members[v].param_count,
        )?;
        check_slot_numeric_witnesses(
            edge_idx,
            &edge.numeric_witnesses,
            u,
            scc.members[u].param_count,
            v,
            scc.members[v].param_count,
        )?;
    }
    Ok(())
}

fn check_slot_numeric_witnesses(
    edge_idx: usize,
    witnesses: &[SlotNumericWitness],
    u: usize,
    caller_arity: u32,
    v: usize,
    callee_arity: u32,
) -> Result<(), TerminationVerifyError> {
    let mut seen: FastHashSet<(u32, u32)> = FastHashSet::default();
    for sw in witnesses {
        if sw.src_param >= caller_arity {
            return Err(TerminationVerifyError::InvalidParamIndex {
                member_idx: u,
                param: sw.src_param,
                arity: caller_arity,
            });
        }
        if sw.dst_param >= callee_arity {
            return Err(TerminationVerifyError::InvalidParamIndex {
                member_idx: v,
                param: sw.dst_param,
                arity: callee_arity,
            });
        }
        if !seen.insert((sw.src_param, sw.dst_param)) {
            return Err(TerminationVerifyError::DuplicateNumericWitness {
                edge_idx,
                src_param: sw.src_param,
                dst_param: sw.dst_param,
            });
        }
    }
    Ok(())
}

fn check_size_edges(
    edges: &[crate::termination::TermSizeEdge],
    u: usize,
    caller_arity: u32,
    v: usize,
    callee_arity: u32,
) -> Result<(), TerminationVerifyError> {
    for se in edges {
        if se.src_param >= caller_arity {
            return Err(TerminationVerifyError::InvalidParamIndex {
                member_idx: u,
                param: se.src_param,
                arity: caller_arity,
            });
        }
        if se.dst_param >= callee_arity {
            return Err(TerminationVerifyError::InvalidParamIndex {
                member_idx: v,
                param: se.dst_param,
                arity: callee_arity,
            });
        }
        if let TermEdgeOrigin::NumericDiv(d) = se.origin
            && d < 2
        {
            return Err(TerminationVerifyError::InvalidNumericDivisor { divisor: d });
        }
    }
    Ok(())
}

fn check_total_member_prerequisites(
    members: &[TerminationMemberSpec],
) -> Result<(), TerminationVerifyError> {
    for (idx, m) in members.iter().enumerate() {
        if m.has_negative_mu_call {
            return Err(TerminationVerifyError::NegativeMuCallNotTotal { member_idx: idx });
        }
        if m.has_indirect_call {
            return Err(TerminationVerifyError::IndirectCallNotTotal { member_idx: idx });
        }
        for ext in &m.external_callees {
            if !ext.is_proved_total {
                return Err(TerminationVerifyError::UnprovedExternalCallee {
                    member_idx: idx,
                    callee: ext.name.clone(),
                });
            }
        }
    }
    Ok(())
}

fn verify_structural_descent(
    scc: &TerminationSccCert,
    member_param: u32,
) -> Result<(), TerminationVerifyError> {
    if scc.call_edges.is_empty() {
        return Err(TerminationVerifyError::MissingCallEdgesForRecursiveProof);
    }
    let arity0 = scc.members[0].param_count;
    if member_param >= arity0 {
        return Err(TerminationVerifyError::InvalidParamIndex {
            member_idx: 0,
            param: member_param,
            arity: arity0,
        });
    }
    for (edge_idx, edge) in scc.call_edges.iter().enumerate() {
        let ok = edge.caller == 0
            && edge.callee == 0
            && edge.edges.iter().any(|se| {
                se.src_param == member_param
                    && se.dst_param == member_param
                    && se.rel == TermSizeRel::Strict
                    && se.origin == TermEdgeOrigin::StructuralSubterm
            });
        if !ok {
            return Err(TerminationVerifyError::MissingStrictStructuralEdge {
                edge_idx,
                param: member_param,
            });
        }
    }
    Ok(())
}

fn verify_numeric_descent(
    scc: &TerminationSccCert,
    member_param: u32,
    lower_bound: &Int,
) -> Result<(), TerminationVerifyError> {
    if scc.call_edges.is_empty() {
        return Err(TerminationVerifyError::MissingCallEdgesForRecursiveProof);
    }
    let arity0 = scc.members[0].param_count;
    if member_param >= arity0 {
        return Err(TerminationVerifyError::InvalidParamIndex {
            member_idx: 0,
            param: member_param,
            arity: arity0,
        });
    }
    for (edge_idx, edge) in scc.call_edges.iter().enumerate() {
        let Some(witness) = edge.numeric_witness_for(member_param, member_param) else {
            return Err(TerminationVerifyError::MissingNumericWitness { edge_idx });
        };
        let origin_matches = edge.caller == 0
            && edge.callee == 0
            && edge.edges.iter().any(|se| {
                se.src_param == member_param
                    && se.dst_param == member_param
                    && se.rel == TermSizeRel::Strict
                    && matches!(
                        (se.origin, witness),
                        (
                            TermEdgeOrigin::NumericDiff,
                            NumericEdgeWitness::LinearDecrease { .. }
                        ) | (
                            TermEdgeOrigin::NumericDiv(_),
                            NumericEdgeWitness::ConstantHalving { .. }
                        )
                    )
                    && match (se.origin, witness) {
                        (
                            TermEdgeOrigin::NumericDiv(d),
                            NumericEdgeWitness::ConstantHalving { divisor, .. },
                        ) => d == *divisor,
                        _ => true,
                    }
            });
        if !origin_matches {
            return Err(TerminationVerifyError::MissingNumericWitness { edge_idx });
        }
        verify_strict_numeric_edge_witness(Some(lower_bound), witness)?;
    }
    Ok(())
}

fn verify_finite_combinators(
    sites: &[CombinatorSiteWitness],
) -> Result<(), TerminationVerifyError> {
    if sites.is_empty() {
        return Err(TerminationVerifyError::EmptyCombinatorSites);
    }
    for (site_idx, site) in sites.iter().enumerate() {
        if !site.is_finite_receiver {
            return Err(TerminationVerifyError::NonFiniteCombinator { site_idx });
        }
        if !site.body_is_total {
            return Err(TerminationVerifyError::NonTotalCombinatorBody { site_idx });
        }
    }
    Ok(())
}

fn verify_bounded_loops(loops: &[LoopWitnessKind]) -> Result<(), TerminationVerifyError> {
    if loops.is_empty() {
        return Err(TerminationVerifyError::EmptyLoopObligations);
    }
    for (loop_idx, lp) in loops.iter().enumerate() {
        match lp {
            LoopWitnessKind::FiniteFor { domain_is_finite } => {
                if !*domain_is_finite {
                    return Err(TerminationVerifyError::NonFiniteForDomain { loop_idx });
                }
            }
            LoopWitnessKind::NumericVariant {
                initialized,
                not_shadowed,
                floor_bound,
                witness,
            } => {
                if !*initialized || !*not_shadowed {
                    return Err(TerminationVerifyError::ShadowedOrUninitializedLoopVariant {
                        loop_idx,
                    });
                }
                verify_strict_numeric_edge_witness(Some(floor_bound), witness)?;
            }
            LoopWitnessKind::FiniteFix { height } => {
                let positive = match height {
                    FixHeightWitness::FiniteDomain { max_height } => *max_height >= 1,
                    FixHeightWitness::InvariantJoin { invariant_operands } => {
                        *invariant_operands >= 1
                    }
                };
                if !positive {
                    return Err(TerminationVerifyError::NonFiniteFixHeight { loop_idx });
                }
            }
        }
    }
    Ok(())
}

fn verify_explicit_measure(
    scc: &TerminationSccCert,
    member_measures: &[AffineMeasure],
    call_witnesses: &[MeasureCallWitness],
) -> Result<(), TerminationVerifyError> {
    if scc.call_edges.is_empty() {
        return Err(TerminationVerifyError::MissingCallEdgesForRecursiveProof);
    }
    if member_measures.len() != scc.members.len() {
        return Err(TerminationVerifyError::MeasureCountMismatch {
            expected: scc.members.len(),
            found: member_measures.len(),
        });
    }
    for (idx, (m, aff)) in scc.members.iter().zip(member_measures.iter()).enumerate() {
        check_affine_measure(idx, aff, m.param_count)?;
    }
    let mut covered = vec![false; scc.call_edges.len()];
    for w in call_witnesses {
        let eidx = w.call_edge_idx as usize;
        if eidx >= scc.call_edges.len() || covered[eidx] {
            return Err(TerminationVerifyError::MissingMeasureWitness { edge_idx: eidx });
        }
        covered[eidx] = true;
        let edge = &scc.call_edges[eidx];
        let u = edge.caller as usize;
        let v = edge.callee as usize;
        verify_measure_floor_witness(&member_measures[u], &w.floor)?;
        verify_measure_decrease_witness(
            &member_measures[u],
            scc.members[u].param_count,
            v,
            &member_measures[v],
            &w.decrease,
        )?;
    }
    for (edge_idx, &ok) in covered.iter().enumerate() {
        if !ok {
            return Err(TerminationVerifyError::MissingMeasureWitness { edge_idx });
        }
    }
    Ok(())
}

fn verify_memory_obligation(
    scc: &TerminationSccCert,
) -> Result<(bool, Option<u64>), TerminationVerifyError> {
    if !scc.claim_preallocated {
        return match scc.claimed_static_bytes {
            None => Ok((false, None)),
            Some(claimed) => Err(TerminationVerifyError::UnclaimedStaticBytes { claimed }),
        };
    }
    let mut max_frame = 0u64;
    let mut max_ext = 0u64;
    for (member_idx, m) in scc.members.iter().enumerate() {
        if m.has_heap_alloc {
            return Err(TerminationVerifyError::PreallocatedHeapAlloc { member_idx });
        }
        if m.has_combinator_alloc {
            return Err(TerminationVerifyError::PreallocatedCombinatorAlloc { member_idx });
        }
        max_frame = max_frame.max(m.own_frame_bytes);
        for ext in &m.external_callees {
            let Some(ext_b) = ext.static_bytes else {
                return Err(TerminationVerifyError::PreallocatedUnboundedCallee {
                    member_idx,
                    callee: ext.name.clone(),
                });
            };
            max_ext = max_ext.max(ext_b);
        }
    }
    for (edge_idx, edge) in scc.call_edges.iter().enumerate() {
        if !edge.is_tail_call {
            return Err(TerminationVerifyError::PreallocatedNonTailCall { edge_idx });
        }
    }
    let Some(required) = max_frame.checked_add(max_ext) else {
        return Err(TerminationVerifyError::StaticBytesOverflow);
    };
    if let Some(claimed) = scc.claimed_static_bytes
        && claimed < required
    {
        return Err(TerminationVerifyError::StaticBytesUnderclaimed { claimed, required });
    }
    let verified = scc.claimed_static_bytes.unwrap_or(required);
    Ok((true, Some(verified)))
}
