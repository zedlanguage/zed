//! Acyclicity, Tarjan SCC cycle filtering, and polynomial BKN07 lexicographic
//! ranking verification (`ParamTuple` + `SwapSum`) with mandatory single-domain
//! enforcement, cross-edge floor consistency, and Farkas replay on BOTH strict
//! and weak numeric edges.

use zed_ds::{DiGraphBuilder, NodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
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

struct IndexedCallEdge<'a> {
    best_ev: FastHashMap<(u32, u32), EdgeEvidence>,
    num_witness: FastHashMap<(u32, u32), &'a NumericEdgeWitness>,
}

impl<'a> IndexedCallEdge<'a> {
    fn build(edge: &'a TermCallEdge) -> Self {
        let mut best_ev: FastHashMap<(u32, u32), EdgeEvidence> =
            FastHashMap::with_capacity_and_hasher(edge.edges.len(), Default::default());
        for e in &edge.edges {
            let key = (e.src_param, e.dst_param);
            let next = merge_edge_evidence(best_ev.get(&key).copied(), e);
            best_ev.insert(key, next);
        }
        let mut num_witness: FastHashMap<(u32, u32), &'a NumericEdgeWitness> =
            FastHashMap::with_capacity_and_hasher(edge.numeric_witnesses.len(), Default::default());
        for sw in &edge.numeric_witnesses {
            num_witness
                .entry((sw.src_param, sw.dst_param))
                .or_insert(&sw.witness);
        }
        Self {
            best_ev,
            num_witness,
        }
    }

    fn evidence(&self, src: u32, dst: u32) -> Option<EdgeEvidence> {
        self.best_ev.get(&(src, dst)).copied()
    }

    fn witness(&self, src: u32, dst: u32) -> Option<&'a NumericEdgeWitness> {
        self.num_witness.get(&(src, dst)).copied()
    }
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

    let indexed: Vec<IndexedCallEdge<'_>> =
        scc.call_edges.iter().map(IndexedCallEdge::build).collect();
    let mut verified_numeric: FastHashSet<(usize, u32, u32)> = FastHashSet::default();

    for (level_idx, level) in levels.iter().enumerate() {
        if active.is_empty() {
            return Ok(());
        }
        let eliminated = match level {
            LexLevelSpec::ParamTuple { slots } => verify_param_tuple_level(
                scc,
                &indexed,
                level_idx,
                slots,
                &active,
                &mut verified_numeric,
            )?,
            LexLevelSpec::SwapSum {
                member_idx,
                param_a,
                param_b,
            } => verify_swap_sum_level(
                scc,
                &indexed,
                level_idx,
                (*member_idx, *param_a, *param_b),
                &active,
                &mut verified_numeric,
            )?,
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
    indexed: &[IndexedCallEdge<'_>],
    level_idx: usize,
    slots: &[Option<u32>],
    active: &[usize],
    verified_numeric: &mut FastHashSet<(usize, u32, u32)>,
) -> Result<FastHashSet<usize>, TerminationVerifyError> {
    let mut eliminated = FastHashSet::default();
    let mut level_domain: Option<bool> = None;
    let mut level_floor: Option<&Int> = None;
    for &edge_idx in active {
        let edge = &scc.call_edges[edge_idx];
        let idx_edge = &indexed[edge_idx];
        let (Some(src_slot), Some(dst_slot)) = (
            slots.get(edge.caller as usize).copied().flatten(),
            slots.get(edge.callee as usize).copied().flatten(),
        ) else {
            return Err(TerminationVerifyError::LexUnrankedEdge {
                level_idx,
                edge_idx,
            });
        };
        let Some(rel_kind) = idx_edge.evidence(src_slot, dst_slot) else {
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
            (level_idx, edge_idx),
            idx_edge,
            (src_slot, dst_slot),
            rel_kind,
            &mut level_floor,
            verified_numeric,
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
    indexed: &[IndexedCallEdge<'_>],
    level_idx: usize,
    spec: (u32, u32, u32),
    active: &[usize],
    verified_numeric: &mut FastHashSet<(usize, u32, u32)>,
) -> Result<FastHashSet<usize>, TerminationVerifyError> {
    let (member_idx, param_a, param_b) = spec;
    let mut eliminated = FastHashSet::default();
    let mut level_domain: Option<bool> = None;
    let mut level_floor: Option<&Int> = None;
    for &edge_idx in active {
        let edge = &scc.call_edges[edge_idx];
        let idx_edge = &indexed[edge_idx];
        if edge.caller != member_idx || edge.callee != member_idx {
            return Err(TerminationVerifyError::LexUnrankedEdge {
                level_idx,
                edge_idx,
            });
        }
        let stay_pair = compatible_pair(idx_edge, (param_a, param_a), (param_b, param_b));
        let swap_pair = compatible_pair(idx_edge, (param_a, param_b), (param_b, param_a));
        let Some(((s0, d0, p0), (s1, d1, p1))) = select_best_pair(stay_pair, swap_pair) else {
            return Err(TerminationVerifyError::LexUnrankedEdge {
                level_idx,
                edge_idx,
            });
        };
        check_level_domain(level_idx, edge_idx, p0.is_structural(), &mut level_domain)?;
        verify_edge_evidence(
            (level_idx, edge_idx),
            idx_edge,
            (s0, d0),
            p0,
            &mut level_floor,
            verified_numeric,
        )?;
        verify_edge_evidence(
            (level_idx, edge_idx),
            idx_edge,
            (s1, d1),
            p1,
            &mut level_floor,
            verified_numeric,
        )?;
        if p0.is_strict() || p1.is_strict() {
            eliminated.insert(edge_idx);
        }
    }
    Ok(eliminated)
}

fn compatible_pair(
    idx_edge: &IndexedCallEdge<'_>,
    first: (u32, u32),
    second: (u32, u32),
) -> Option<(SlotEvidence, SlotEvidence)> {
    let e0 = idx_edge.evidence(first.0, first.1)?;
    let e1 = idx_edge.evidence(second.0, second.1)?;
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

fn merge_edge_evidence(cur: Option<EdgeEvidence>, e: &TermSizeEdge) -> EdgeEvidence {
    let cand = match e.rel {
        TermSizeRel::Weak => match e.origin {
            TermEdgeOrigin::StructuralSubterm => EdgeEvidence::WeakStructural,
            TermEdgeOrigin::NumericDiff | TermEdgeOrigin::NumericDiv(_) => {
                EdgeEvidence::WeakNumeric
            }
        },
        TermSizeRel::Strict => match e.origin {
            TermEdgeOrigin::StructuralSubterm => return EdgeEvidence::StrictStructural,
            TermEdgeOrigin::NumericDiff => EdgeEvidence::StrictNumericDiff,
            TermEdgeOrigin::NumericDiv(d) => EdgeEvidence::StrictNumericDiv(d),
        },
    };
    match cur {
        Some(EdgeEvidence::StrictStructural) => EdgeEvidence::StrictStructural,
        None => cand,
        Some(EdgeEvidence::WeakStructural | EdgeEvidence::WeakNumeric) if cand.is_strict() => cand,
        Some(existing) => existing,
    }
}

fn verify_edge_evidence<'a>(
    pos: (usize, usize),
    idx_edge: &IndexedCallEdge<'a>,
    slots: (u32, u32),
    ev: EdgeEvidence,
    level_floor: &mut Option<&'a Int>,
    verified_numeric: &mut FastHashSet<(usize, u32, u32)>,
) -> Result<(), TerminationVerifyError> {
    let (level_idx, edge_idx) = pos;
    let (src_param, dst_param) = slots;
    let witness = match ev {
        EdgeEvidence::WeakStructural | EdgeEvidence::StrictStructural => return Ok(()),
        EdgeEvidence::WeakNumeric => {
            let Some(w) = idx_edge.witness(src_param, dst_param) else {
                return Err(TerminationVerifyError::MissingNumericWitness { edge_idx });
            };
            w
        }
        EdgeEvidence::StrictNumericDiff => {
            let Some(w @ NumericEdgeWitness::LinearDecrease { .. }) =
                idx_edge.witness(src_param, dst_param)
            else {
                return Err(TerminationVerifyError::MissingNumericWitness { edge_idx });
            };
            w
        }
        EdgeEvidence::StrictNumericDiv(d) => {
            let Some(w @ NumericEdgeWitness::ConstantHalving { divisor, .. }) =
                idx_edge.witness(src_param, dst_param)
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
    if verified_numeric.contains(&(edge_idx, src_param, dst_param)) {
        return Ok(());
    }
    verify_numeric_edge_witness(*level_floor, witness)?;
    verified_numeric.insert((edge_idx, src_param, dst_param));
    Ok(())
}

/// Retains strictly those call-edge indices lying inside a directed cycle
/// (SCC of size `>= 2` or self-loop) in `O(|active|)` time regardless of `node_count`.
pub(crate) fn filter_cyclic_edges(
    node_count: usize,
    call_edges: &[TermCallEdge],
    active: &[usize],
) -> Vec<usize> {
    if active.is_empty() {
        return Vec::new();
    }
    let mut dense_id: FastHashMap<u32, u32> =
        FastHashMap::with_capacity_and_hasher(active.len() * 2, Default::default());
    let mut dense_edges: Vec<(usize, u32, u32)> = Vec::with_capacity(active.len());
    for &idx in active {
        let Some(e) = call_edges.get(idx) else {
            continue;
        };
        if (e.caller as usize) >= node_count || (e.callee as usize) >= node_count {
            continue;
        }
        let next_u = dense_id.len() as u32;
        let du = *dense_id.entry(e.caller).or_insert(next_u);
        let next_v = dense_id.len() as u32;
        let dv = *dense_id.entry(e.callee).or_insert(next_v);
        dense_edges.push((idx, du, dv));
    }
    let dense_n = dense_id.len();
    if dense_n == 0 {
        return Vec::new();
    }
    let mut gb = DiGraphBuilder::with_nodes(dense_n);
    let mut self_loop = vec![false; dense_n];
    for &(_, du, dv) in &dense_edges {
        if du == dv {
            self_loop[du as usize] = true;
        }
        gb.add_edge(NodeId(du), NodeId(dv));
    }
    let scc = tarjan_scc(&gb.build());
    let mut out = Vec::with_capacity(dense_edges.len());
    for (idx, du, dv) in dense_edges {
        let cu = scc.component_of[du as usize] as usize;
        let cv = scc.component_of[dv as usize] as usize;
        if cu == cv && (scc.components[cu].len() > 1 || self_loop[du as usize]) {
            out.push(idx);
        }
    }
    out
}
