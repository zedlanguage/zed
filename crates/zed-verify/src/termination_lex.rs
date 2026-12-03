//! Acyclicity, Tarjan SCC cycle filtering, and polynomial BKN07 lexicographic
//! ranking verification (`ParamTuple` + `SwapSum`) with mandatory single-domain
//! enforcement, cross-edge floor consistency, and Farkas replay on BOTH strict
//! and weak numeric edges.

use zed_ds::{DiGraphBuilder, NodeId, tarjan_scc};
use zed_hash::FastHashSet;
use zed_num::Int;

use crate::termination::{
    LexLevelSpec, NumericEdgeWitness, TermCallEdge, TermEdgeOrigin, TermSizeEdge, TermSizeRel,
    TerminationSccCert, TerminationVerifyError,
};
use crate::termination_linear::verify_numeric_edge_witness;

/// Verifies that `scc.call_edges` contains zero directed cycles and zero self-loops.
pub(crate) fn verify_acyclic(scc: &TerminationSccCert) -> Result<(), TerminationVerifyError> {
    let active: Vec<usize> = (0..scc.call_edges.len()).collect();
    if !filter_cyclic_edges(scc.members.len(), &scc.call_edges, &active).is_empty() {
        return Err(TerminationVerifyError::NotAcyclic);
    }
    Ok(())
}

/// Verifies that `levels` are structurally well-formed and eliminate every
/// directed cycle in `scc.call_edges` (rejecting acyclic call graphs).
pub(crate) fn verify_lexicographic_rank(
    scc: &TerminationSccCert,
    levels: &[LexLevelSpec],
) -> Result<(), TerminationVerifyError> {
    if scc.call_edges.is_empty() {
        return Err(TerminationVerifyError::MissingCallEdgesForRecursiveProof);
    }
    if levels.is_empty() {
        return Err(TerminationVerifyError::EmptyLexLevels);
    }
    for (level_idx, level) in levels.iter().enumerate() {
        validate_lex_level(scc, level_idx, level)?;
    }

    let member_count = scc.members.len();
    let all_edges: Vec<usize> = (0..scc.call_edges.len()).collect();
    let mut active = filter_cyclic_edges(member_count, &scc.call_edges, &all_edges);
    if active.is_empty() {
        return Err(TerminationVerifyError::MissingCallEdgesForRecursiveProof);
    }

    for (level_idx, level) in levels.iter().enumerate() {
        if active.is_empty() {
            return Ok(());
        }
        let eliminated = match level {
            LexLevelSpec::ParamTuple { slots } => {
                verify_param_tuple_level(scc, level_idx, slots, &active)?
            }
            LexLevelSpec::SwapSum {
                member_idx,
                param_a,
                param_b,
            } => verify_swap_sum_level(scc, level_idx, *member_idx, *param_a, *param_b, &active)?,
        };
        if eliminated.is_empty() {
            return Err(TerminationVerifyError::LexNoProgress { level_idx });
        }
        active.retain(|idx| !eliminated.contains(idx));
        active = filter_cyclic_edges(member_count, &scc.call_edges, &active);
    }

    if !active.is_empty() {
        return Err(TerminationVerifyError::LexCycleSurvives);
    }
    Ok(())
}

fn validate_lex_level(
    scc: &TerminationSccCert,
    level_idx: usize,
    level: &LexLevelSpec,
) -> Result<(), TerminationVerifyError> {
    match level {
        LexLevelSpec::ParamTuple { slots } => {
            if slots.len() != scc.members.len() {
                return Err(TerminationVerifyError::LexLevelArityMismatch {
                    level_idx,
                    expected: scc.members.len(),
                    found: slots.len(),
                });
            }
            for (m_idx, opt_slot) in slots.iter().enumerate() {
                if let Some(slot) = *opt_slot {
                    let arity = scc.members[m_idx].param_count;
                    if slot >= arity {
                        return Err(TerminationVerifyError::InvalidParamIndex {
                            member_idx: m_idx,
                            param: slot,
                            arity,
                        });
                    }
                }
            }
        }
        LexLevelSpec::SwapSum {
            member_idx,
            param_a,
            param_b,
        } => {
            let m_idx = *member_idx as usize;
            if m_idx >= scc.members.len() {
                return Err(TerminationVerifyError::InvalidMemberIndex {
                    edge_idx: 0,
                    caller: *member_idx,
                    callee: *member_idx,
                });
            }
            let arity = scc.members[m_idx].param_count;
            if param_a == param_b || *param_a >= arity || *param_b >= arity {
                return Err(TerminationVerifyError::InvalidSwapSum {
                    level_idx,
                    param_a: *param_a,
                    param_b: *param_b,
                });
            }
        }
    }
    Ok(())
}

fn check_level_domain(
    level_idx: usize,
    edge_idx: usize,
    is_structural: bool,
    level_domain: &mut Option<bool>,
) -> Result<(), TerminationVerifyError> {
    match *level_domain {
        None => {
            *level_domain = Some(is_structural);
            Ok(())
        }
        Some(expected) if expected == is_structural => Ok(()),
        Some(_) => Err(TerminationVerifyError::LexDomainMismatch {
            level_idx,
            edge_idx,
        }),
    }
}

fn verify_param_tuple_level(
    scc: &TerminationSccCert,
    level_idx: usize,
    slots: &[Option<u32>],
    active: &[usize],
) -> Result<FastHashSet<usize>, TerminationVerifyError> {
    let mut eliminated = FastHashSet::default();
    let mut level_domain: Option<bool> = None;
    let mut level_floor: Option<&Int> = None;
    for &edge_idx in active {
        let edge = &scc.call_edges[edge_idx];
        let (Some(src_slot), Some(dst_slot)) =
            (slots[edge.caller as usize], slots[edge.callee as usize])
        else {
            return Err(TerminationVerifyError::LexUnrankedEdge {
                level_idx,
                edge_idx,
            });
        };
        let Some(rel_kind) = best_edge_evidence(&edge.edges, src_slot, dst_slot) else {
            return Err(TerminationVerifyError::LexUnrankedEdge {
                level_idx,
                edge_idx,
            });
        };
        check_level_domain(
            level_idx,
            edge_idx,
            rel_kind.is_structural(),
            &mut level_domain,
        )?;
        verify_edge_evidence(
            level_idx,
            edge_idx,
            edge,
            src_slot,
            dst_slot,
            rel_kind,
            &mut level_floor,
        )?;
        if rel_kind.is_strict() {
            eliminated.insert(edge_idx);
        }
    }
    Ok(eliminated)
}

type SlotEvidence = (u32, u32, EdgeEvidence);

fn verify_swap_sum_level(
    scc: &TerminationSccCert,
    level_idx: usize,
    member_idx: u32,
    param_a: u32,
    param_b: u32,
    active: &[usize],
) -> Result<FastHashSet<usize>, TerminationVerifyError> {
    let mut eliminated = FastHashSet::default();
    let mut level_domain: Option<bool> = None;
    let mut level_floor: Option<&Int> = None;
    for &edge_idx in active {
        let edge = &scc.call_edges[edge_idx];
        if edge.caller != member_idx || edge.callee != member_idx {
            return Err(TerminationVerifyError::LexUnrankedEdge {
                level_idx,
                edge_idx,
            });
        }
        let stay_pair = compatible_pair(&edge.edges, (param_a, param_a), (param_b, param_b));
        let swap_pair = compatible_pair(&edge.edges, (param_a, param_b), (param_b, param_a));
        let Some(((s0, d0, p0), (s1, d1, p1))) = select_best_pair(stay_pair, swap_pair) else {
            return Err(TerminationVerifyError::LexUnrankedEdge {
                level_idx,
                edge_idx,
            });
        };
        check_level_domain(level_idx, edge_idx, p0.is_structural(), &mut level_domain)?;
        verify_edge_evidence(level_idx, edge_idx, edge, s0, d0, p0, &mut level_floor)?;
        verify_edge_evidence(level_idx, edge_idx, edge, s1, d1, p1, &mut level_floor)?;
        if p0.is_strict() || p1.is_strict() {
            eliminated.insert(edge_idx);
        }
    }
    Ok(eliminated)
}

fn compatible_pair(
    edges: &[TermSizeEdge],
    first: (u32, u32),
    second: (u32, u32),
) -> Option<(SlotEvidence, SlotEvidence)> {
    let e0 = best_edge_evidence(edges, first.0, first.1)?;
    let e1 = best_edge_evidence(edges, second.0, second.1)?;
    e0.domain_matches(e1)
        .then_some(((first.0, first.1, e0), (second.0, second.1, e1)))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EdgeEvidence {
    WeakStructural,
    WeakNumeric,
    StrictStructural,
    StrictNumericDiff,
    StrictNumericDiv(i64),
}

impl EdgeEvidence {
    const fn is_strict(self) -> bool {
        !matches!(self, Self::WeakStructural | Self::WeakNumeric)
    }

    const fn is_structural(self) -> bool {
        matches!(self, Self::WeakStructural | Self::StrictStructural)
    }

    const fn domain_matches(self, other: Self) -> bool {
        self.is_structural() == other.is_structural()
    }
}

fn select_best_pair(
    stay: Option<(SlotEvidence, SlotEvidence)>,
    swap: Option<(SlotEvidence, SlotEvidence)>,
) -> Option<(SlotEvidence, SlotEvidence)> {
    match (stay, swap) {
        (Some(p), Some(_)) if p.0.2.is_strict() || p.1.2.is_strict() => Some(p),
        (Some(_), Some(q)) => Some(q),
        (Some(p), None) | (None, Some(p)) => Some(p),
        (None, None) => None,
    }
}

fn best_edge_evidence(edges: &[TermSizeEdge], src: u32, dst: u32) -> Option<EdgeEvidence> {
    let mut best: Option<EdgeEvidence> = None;
    for e in edges {
        if e.src_param != src || e.dst_param != dst {
            continue;
        }
        let cand = match e.rel {
            TermSizeRel::Weak => match e.origin {
                TermEdgeOrigin::StructuralSubterm => EdgeEvidence::WeakStructural,
                TermEdgeOrigin::NumericDiff | TermEdgeOrigin::NumericDiv(_) => {
                    EdgeEvidence::WeakNumeric
                }
            },
            TermSizeRel::Strict => match e.origin {
                TermEdgeOrigin::StructuralSubterm => return Some(EdgeEvidence::StrictStructural),
                TermEdgeOrigin::NumericDiff => EdgeEvidence::StrictNumericDiff,
                TermEdgeOrigin::NumericDiv(d) => EdgeEvidence::StrictNumericDiv(d),
            },
        };
        if best.is_none()
            || (cand.is_strict()
                && matches!(
                    best,
                    Some(EdgeEvidence::WeakStructural | EdgeEvidence::WeakNumeric)
                ))
        {
            best = Some(cand);
        }
    }
    best
}

fn verify_edge_evidence<'a>(
    level_idx: usize,
    edge_idx: usize,
    edge: &'a TermCallEdge,
    src_param: u32,
    dst_param: u32,
    ev: EdgeEvidence,
    level_floor: &mut Option<&'a Int>,
) -> Result<(), TerminationVerifyError> {
    let witness = match ev {
        EdgeEvidence::WeakStructural | EdgeEvidence::StrictStructural => return Ok(()),
        EdgeEvidence::WeakNumeric => {
            let Some(w) = edge.numeric_witness_for(src_param, dst_param) else {
                return Err(TerminationVerifyError::MissingNumericWitness { edge_idx });
            };
            w
        }
        EdgeEvidence::StrictNumericDiff => {
            let Some(w @ NumericEdgeWitness::LinearDecrease { .. }) =
                edge.numeric_witness_for(src_param, dst_param)
            else {
                return Err(TerminationVerifyError::MissingNumericWitness { edge_idx });
            };
            w
        }
        EdgeEvidence::StrictNumericDiv(d) => {
            let Some(w @ NumericEdgeWitness::ConstantHalving { divisor, .. }) =
                edge.numeric_witness_for(src_param, dst_param)
            else {
                return Err(TerminationVerifyError::MissingNumericWitness { edge_idx });
            };
            if *divisor != d {
                return Err(TerminationVerifyError::MissingNumericWitness { edge_idx });
            }
            w
        }
    };
    let lb = witness.lower_bound();
    match *level_floor {
        None => *level_floor = Some(lb),
        Some(expected) if expected != lb => {
            return Err(TerminationVerifyError::LexFloorMismatch {
                level_idx,
                edge_idx,
            });
        }
        Some(_) => {}
    }
    verify_numeric_edge_witness(*level_floor, witness)
}

/// Retains strictly those call-edge indices lying inside a directed cycle
/// (SCC of size `>= 2` or self-loop) using `zed_ds::tarjan_scc`.
pub(crate) fn filter_cyclic_edges(
    node_count: usize,
    call_edges: &[TermCallEdge],
    active: &[usize],
) -> Vec<usize> {
    if active.is_empty() {
        return Vec::new();
    }
    let mut gb = DiGraphBuilder::with_nodes(node_count);
    let mut self_loop = vec![false; node_count];
    for &idx in active {
        let e = &call_edges[idx];
        let u = e.caller as usize;
        let v = e.callee as usize;
        if u == v {
            self_loop[u] = true;
        }
        gb.add_edge(NodeId(e.caller), NodeId(e.callee));
    }
    let scc = tarjan_scc(&gb.build());
    let mut comp_sizes = vec![0usize; scc.components.len()];
    for (cid, comp) in scc.components.iter().enumerate() {
        comp_sizes[cid] = comp.len();
    }
    active
        .iter()
        .copied()
        .filter(|&idx| {
            let e = &call_edges[idx];
            let cu = scc.component_of[e.caller as usize] as usize;
            let cv = scc.component_of[e.callee as usize] as usize;
            cu == cv && (comp_sizes[cu] > 1 || self_loop[e.caller as usize])
        })
        .collect()
}
