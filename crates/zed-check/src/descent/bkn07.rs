//! Strictly polynomial BKN07 size-change lexicographic rank synthesis
//! (`design/05-02 §4.3`, Ben-Amram & Lee TOPLAS 2007).
//!
//! Operates per strongly connected component (`SCC`) of functions without ever
//! forming exponential PSPACE transitive closures of size-change graphs:
//! 1. Filters remaining call-site graphs to active cycles via `zed_ds::tarjan_scc`.
//! 2. Searches for a valid parameter assignment `pi: SCC -> param_idx` (using
//!    deterministic witness-seed arc-consistency propagation across mutual SCCs,
//!    plus a polynomial symmetric-swap sum-descent fallback for single-function
//!    parameter-swapping recursions such as `f(a, b) -> f(b, a - 1)`).
//! 3. Eliminates all call sites carrying a `Strict` edge under `pi` and repeats
//!    until zero cyclic call sites remain, or returns an exact [`CycleWitness`].

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;

use crate::descent::{
    CycleWitness, CycleWitnessReason, DescentOrigin, LexRankLevel, LexRankSlot, SizeChangeGraph,
    SizeRel,
};

/// Homogeneous well-founded order domain required across a single BKN07 level.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EdgeDomain {
    Structural,
    Numeric,
}

const fn edge_domain(origin: DescentOrigin) -> Option<EdgeDomain> {
    match origin {
        DescentOrigin::StructuralSubterm => Some(EdgeDomain::Structural),
        DescentOrigin::NumericDiff | DescentOrigin::NumericDiv(_) => Some(EdgeDomain::Numeric),
        DescentOrigin::ExplicitMeasure => None,
    }
}

/// Parameter signature metadata for one member function of a recursive SCC.
#[derive(Clone, Debug)]
pub(crate) struct SccFnParams {
    pub(crate) def_id: DefId,
    pub(crate) param_names: Vec<SymId>,
}

/// Successful BKN07 lexicographic ranking synthesis result for one recursive SCC.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct BknRankResult {
    /// Ordered lexicographic ranking levels `[L_0, L_1, ...]`.
    pub(crate) levels: Vec<LexRankLevel>,
    /// True iff any level used a symmetric parameter-swap sum decrease.
    pub(crate) used_swap_sum: bool,
}

/// Synthesizes a polynomial lexicographic parameter ranking for the recursive
/// SCC `members` and its intra-SCC call-site [`SizeChangeGraph`]s, or returns
/// an exact deterministic [`CycleWitness`] when no ranking exists.
pub(crate) fn infer_bkn07_ranking(
    members: &[SccFnParams],
    graphs: &[SizeChangeGraph],
) -> Result<BknRankResult, CycleWitness> {
    let mut def_to_local: FastHashMap<DefId, usize> = FastHashMap::default();
    for (i, m) in members.iter().enumerate() {
        def_to_local.insert(m.def_id, i);
    }

    let mut active_indices: Vec<usize> = graphs
        .iter()
        .enumerate()
        .filter(|(_, g)| {
            def_to_local.contains_key(&g.caller) && def_to_local.contains_key(&g.callee)
        })
        .map(|(idx, _)| idx)
        .collect();

    let mut levels: Vec<LexRankLevel> = Vec::new();
    let mut used_swap_sum = false;

    loop {
        let cyclic = filter_cyclic_calls(members.len(), &def_to_local, graphs, &active_indices);
        if cyclic.is_empty() {
            return Ok(BknRankResult {
                levels,
                used_swap_sum,
            });
        }
        active_indices = cyclic;

        if let Some((assignment, strict_calls)) =
            find_lex_level(members, &def_to_local, graphs, &active_indices)
        {
            levels.push(build_rank_level(members, &assignment));
            let eliminated: FastHashSet<usize> = strict_calls.into_iter().collect();
            active_indices.retain(|idx| !eliminated.contains(idx));
            continue;
        }

        if let Some((swap_slots, strict_calls)) =
            find_single_fn_swap_level(members, &def_to_local, graphs, &active_indices)
        {
            used_swap_sum = true;
            levels.push(swap_slots);
            let eliminated: FastHashSet<usize> = strict_calls.into_iter().collect();
            active_indices.retain(|idx| !eliminated.contains(idx));
            continue;
        }

        return Err(build_cycle_witness(members, graphs, &active_indices));
    }
}

/// Retains strictly those call-site indices in `active` that lie inside a
/// directed cycle (an SCC with `>= 2` vertices or a self-loop).
fn filter_cyclic_calls(
    node_count: usize,
    def_to_local: &FastHashMap<DefId, usize>,
    graphs: &[SizeChangeGraph],
    active: &[usize],
) -> Vec<usize> {
    if active.is_empty() {
        return Vec::new();
    }
    let mut gb = DiGraphBuilder::with_nodes(node_count);
    let mut self_loop = vec![false; node_count];
    for &idx in active {
        let g = &graphs[idx];
        let u = def_to_local[&g.caller];
        let v = def_to_local[&g.callee];
        if u == v {
            self_loop[u] = true;
        }
        gb.add_edge(DsNodeId(u as u32), DsNodeId(v as u32));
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
            let g = &graphs[idx];
            let u = def_to_local[&g.caller];
            let v = def_to_local[&g.callee];
            let cu = scc.component_of[u];
            let cv = scc.component_of[v];
            cu == cv && (comp_sizes[cu as usize] > 1 || self_loop[u])
        })
        .collect()
}

/// Polynomial BKN07 level search: finds a parameter choice `pi[u]` for every
/// function participating in `active` such that every call in `active` has a
/// non-increasing edge `(pi[caller] -> pi[callee])` and at least one has `Strict`.
fn find_lex_level(
    members: &[SccFnParams],
    def_to_local: &FastHashMap<DefId, usize>,
    graphs: &[SizeChangeGraph],
    active: &[usize],
) -> Option<(Vec<Option<usize>>, Vec<usize>)> {
    let mut active_fns = vec![false; members.len()];
    for &idx in active {
        active_fns[def_to_local[&graphs[idx].caller]] = true;
        active_fns[def_to_local[&graphs[idx].callee]] = true;
    }

    // Fast path for single-function SCC (`s == 1`): try parameters in deterministic order.
    let active_fn_list: Vec<usize> = active_fns
        .iter()
        .enumerate()
        .filter_map(|(i, &a)| a.then_some(i))
        .collect();
    if active_fn_list.len() == 1 {
        let u = active_fn_list[0];
        for p in 0..members[u].param_names.len() {
            let mut assign = vec![None; members.len()];
            assign[u] = Some(p);
            for domain in [EdgeDomain::Structural, EdgeDomain::Numeric] {
                if let Some(strict_calls) =
                    verify_assignment(&assign, domain, def_to_local, graphs, active)
                {
                    return Some((assign, strict_calls));
                }
            }
        }
        return None;
    }

    // General mutual SCC: seed from each strict edge in deterministic order and
    // run polynomial single-domain arc-consistency propagation across `active`.
    let mut scratch = Vec::new();
    for &seed_idx in active {
        let g = &graphs[seed_idx];
        let u = def_to_local[&g.caller];
        let v = def_to_local[&g.callee];
        for edge in &g.edges {
            if edge.rel != SizeRel::Strict {
                continue;
            }
            if u == v && edge.src_param != edge.dst_param {
                continue;
            }
            let Some(domain) = edge_domain(edge.origin) else {
                continue;
            };
            if let Some((assign, strict_calls)) = propagate_from_seed(
                members,
                &active_fns,
                domain,
                def_to_local,
                graphs,
                active,
                (u, edge.src_param),
                (v, edge.dst_param),
                &mut scratch,
            ) {
                return Some((assign, strict_calls));
            }
        }
    }
    None
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-domain seed propagation threads shared SCC tables and reusable scratch buffer"
)]
fn propagate_from_seed(
    members: &[SccFnParams],
    active_fns: &[bool],
    domain: EdgeDomain,
    def_to_local: &FastHashMap<DefId, usize>,
    graphs: &[SizeChangeGraph],
    active: &[usize],
    seed_src: (usize, usize),
    seed_dst: (usize, usize),
    scratch: &mut Vec<usize>,
) -> Option<(Vec<Option<usize>>, Vec<usize>)> {
    let mut cands: Vec<Vec<usize>> = members
        .iter()
        .enumerate()
        .map(|(i, m)| {
            if active_fns[i] {
                (0..m.param_names.len()).collect()
            } else {
                Vec::new()
            }
        })
        .collect();
    cands[seed_src.0] = vec![seed_src.1];
    cands[seed_dst.0] = vec![seed_dst.1];

    if !arc_consistent_prune(
        &mut cands,
        active_fns,
        domain,
        def_to_local,
        graphs,
        active,
        scratch,
    ) {
        return None;
    }
    // Deterministically fix any remaining multi-candidate active functions.
    for u in 0..members.len() {
        if !active_fns[u] {
            continue;
        }
        if cands[u].len() > 1 {
            let chosen = cands[u][0];
            cands[u] = vec![chosen];
            if !arc_consistent_prune(
                &mut cands,
                active_fns,
                domain,
                def_to_local,
                graphs,
                active,
                scratch,
            ) {
                return None;
            }
        }
    }
    let assign: Vec<Option<usize>> = cands.iter().map(|c| c.first().copied()).collect();
    let strict_calls = verify_assignment(&assign, domain, def_to_local, graphs, active)?;
    Some((assign, strict_calls))
}

fn arc_consistent_prune(
    cands: &mut [Vec<usize>],
    active_fns: &[bool],
    domain: EdgeDomain,
    def_to_local: &FastHashMap<DefId, usize>,
    graphs: &[SizeChangeGraph],
    active: &[usize],
    scratch: &mut Vec<usize>,
) -> bool {
    loop {
        let mut changed = false;
        for &idx in active {
            let g = &graphs[idx];
            let u = def_to_local[&g.caller];
            let v = def_to_local[&g.callee];
            changed |= prune_call_cands(cands, g, domain, u, v, scratch);
            if (active_fns[u] && cands[u].is_empty()) || (active_fns[v] && cands[v].is_empty()) {
                return false;
            }
        }
        if !changed {
            return true;
        }
    }
}

/// Checks whether every edge in `g` from `src_set` to `dst_set` under `domain` exists.
fn prune_call_cands(
    cands: &mut [Vec<usize>],
    g: &SizeChangeGraph,
    domain: EdgeDomain,
    u: usize,
    v: usize,
    scratch: &mut Vec<usize>,
) -> bool {
    let has_fwd = |p: usize, dsts: &[usize]| {
        g.edges.iter().any(|e| {
            edge_domain(e.origin) == Some(domain) && e.src_param == p && dsts.contains(&e.dst_param)
        })
    };
    let has_bwd = |q: usize, srcs: &[usize]| {
        g.edges.iter().any(|e| {
            edge_domain(e.origin) == Some(domain) && e.dst_param == q && srcs.contains(&e.src_param)
        })
    };
    if let Some((cu, cv)) = split_two_mut(cands, u, v) {
        let (bu, bv) = (cu.len(), cv.len());
        cu.retain(|&p| has_fwd(p, cv));
        cv.retain(|&q| has_bwd(q, cu));
        cu.len() < bu || cv.len() < bv
    } else {
        let cu = &mut cands[u];
        let before = cu.len();
        scratch.clear();
        scratch.extend_from_slice(cu);
        cu.retain(|&p| has_fwd(p, scratch));
        scratch.clear();
        scratch.extend_from_slice(cu);
        cu.retain(|&q| has_bwd(q, scratch));
        cu.len() < before
    }
}

fn split_two_mut<T>(slice: &mut [T], i: usize, j: usize) -> Option<(&mut T, &mut T)> {
    if i == j || i >= slice.len() || j >= slice.len() {
        return None;
    }
    if i < j {
        let (left, right) = slice.split_at_mut(j);
        Some((&mut left[i], &mut right[0]))
    } else {
        let (left, right) = slice.split_at_mut(i);
        Some((&mut right[0], &mut left[j]))
    }
}

fn verify_assignment(
    assign: &[Option<usize>],
    domain: EdgeDomain,
    def_to_local: &FastHashMap<DefId, usize>,
    graphs: &[SizeChangeGraph],
    active: &[usize],
) -> Option<Vec<usize>> {
    let mut strict_calls = Vec::new();
    for &idx in active {
        let g = &graphs[idx];
        let (p, q) = assign[def_to_local[&g.caller]].zip(assign[def_to_local[&g.callee]])?;
        let best = edge_rel(g, p, q, domain)?;
        if best == SizeRel::Strict {
            strict_calls.push(idx);
        }
    }
    (!strict_calls.is_empty()).then_some(strict_calls)
}

/// Polynomial single-function symmetric-swap sum-descent check (`f(a, b) -> f(b, a - 1)`):
/// detects a pair `(i, j)` of parameters where every active call maps `{i, j}`
/// bijectively onto `{i, j}` via homogeneous-domain `<=`/`<` edges with at least one `<`.
fn find_single_fn_swap_level(
    members: &[SccFnParams],
    def_to_local: &FastHashMap<DefId, usize>,
    graphs: &[SizeChangeGraph],
    active: &[usize],
) -> Option<(LexRankLevel, Vec<usize>)> {
    if members.len() != 1 {
        return None;
    }
    let m = &members[0];
    let arity = m.param_names.len();
    for i in 0..arity {
        for j in (i + 1)..arity {
            for domain in [EdgeDomain::Structural, EdgeDomain::Numeric] {
                if let Some(strict_calls) =
                    check_swap_pair(i, j, domain, def_to_local, graphs, active)
                {
                    let slot = |idx: usize| LexRankSlot {
                        def_id: m.def_id,
                        param_index: idx,
                        param_name: m.param_names[idx],
                    };
                    return Some((
                        LexRankLevel {
                            def_params: vec![slot(i), slot(j)],
                        },
                        strict_calls,
                    ));
                }
            }
        }
    }
    None
}

fn check_swap_pair(
    i: usize,
    j: usize,
    domain: EdgeDomain,
    _def_to_local: &FastHashMap<DefId, usize>,
    graphs: &[SizeChangeGraph],
    active: &[usize],
) -> Option<Vec<usize>> {
    let mut strict_calls = Vec::new();
    for &idx in active {
        let g = &graphs[idx];
        let id_ok = edge_rel(g, i, i, domain).zip(edge_rel(g, j, j, domain));
        let sw_ok = edge_rel(g, i, j, domain).zip(edge_rel(g, j, i, domain));
        let best_pair = match (id_ok, sw_ok) {
            (Some(p), Some(_)) if p.0 == SizeRel::Strict || p.1 == SizeRel::Strict => p,
            (Some(_), Some(q)) => q,
            (Some(p), None) | (None, Some(p)) => p,
            (None, None) => return None,
        };
        if best_pair.0 == SizeRel::Strict || best_pair.1 == SizeRel::Strict {
            strict_calls.push(idx);
        }
    }
    (!strict_calls.is_empty()).then_some(strict_calls)
}

fn edge_rel(g: &SizeChangeGraph, src: usize, dst: usize, domain: EdgeDomain) -> Option<SizeRel> {
    let mut out = None;
    for e in &g.edges {
        if e.src_param == src && e.dst_param == dst && edge_domain(e.origin) == Some(domain) {
            if e.rel == SizeRel::Strict {
                return Some(SizeRel::Strict);
            }
            out = Some(SizeRel::Weak);
        }
    }
    out
}

fn build_rank_level(members: &[SccFnParams], assign: &[Option<usize>]) -> LexRankLevel {
    let mut def_params = Vec::new();
    for (u, m) in members.iter().enumerate() {
        if let Some(p) = assign[u] {
            def_params.push(LexRankSlot {
                def_id: m.def_id,
                param_index: p,
                param_name: m.param_names[p],
            });
        }
    }
    def_params.sort_by_key(|slot| slot.def_id);
    LexRankLevel { def_params }
}

fn build_cycle_witness(
    members: &[SccFnParams],
    graphs: &[SizeChangeGraph],
    active: &[usize],
) -> CycleWitness {
    let mut cycle_defs: Vec<DefId> = members.iter().map(|m| m.def_id).collect();
    cycle_defs.sort_unstable();
    cycle_defs.dedup();
    let call_sites: Vec<SizeChangeGraph> = active.iter().map(|&i| graphs[i].clone()).collect();
    CycleWitness {
        cycle_defs,
        call_sites,
        reason: CycleWitnessReason::NoLexicographicRank,
    }
}
