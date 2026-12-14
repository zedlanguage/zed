#![forbid(unsafe_code)]

//! Callee-first verified [`TerminationCert`] selection and call-graph recursive
//! SCC detection for [`crate::ddg_emit`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_stage::RecEffectsTable;
use zed_verify::{DisjointWriteWitness, TerminationCert, verify_termination_certs_against_zir};
use zed_zir::{
    ApplyTarget, ConstVal, DdgEdgeRank, FuncId, NodeKind, PrimOp, RegionId, RegionKind, ValueId,
    ValueOrigin, ZirModule,
};

/// Collects callee-first verified [`TerminationCert`]s covering every recursive
/// SCC in `module` (plus transitive external callees) and maps each certified
/// recursive `FuncId` to its `scc_id`.
pub(crate) fn collect_verified_rec_certs(
    module: &ZirModule,
    rec_effects: &RecEffectsTable,
    interner: &Interner,
) -> (Vec<TerminationCert>, FastHashMap<FuncId, u32>) {
    let rec_fids = find_recursive_funcs(module);
    if rec_fids.is_empty() || rec_effects.sccs.is_empty() {
        return (Vec::new(), FastHashMap::default());
    }
    let unique_by_name = index_unique_funcs_by_name(module, interner);
    let mut needed: FastHashSet<&str> = FastHashSet::default();
    for &fid in &rec_fids {
        if let Some(func) = module.funcs.get(fid)
            && let Some(name) = interner.resolve(func.name)
        {
            needed.insert(name);
        }
    }
    let include = mark_needed_sccs(rec_effects, &unique_by_name, &mut needed);
    let mut candidates = Vec::new();
    for (idx, scc) in rec_effects.sccs.iter().enumerate() {
        if include[idx]
            && let Some(tc) = &scc.cert
        {
            candidates.push(tc.clone());
        }
    }
    let certs = filter_valid_rec_certs(module, interner, candidates);
    let mut rec_func_scc: FastHashMap<FuncId, u32> =
        FastHashMap::with_capacity_and_hasher(rec_fids.len(), Default::default());
    for tc in &certs {
        for m in &tc.scc.members {
            if let Some((fid, _)) = unique_by_name.get(m.name.as_str()).copied().flatten()
                && rec_fids.contains(&fid)
            {
                rec_func_scc.insert(fid, tc.scc.scc_id);
            }
        }
    }
    (certs, rec_func_scc)
}

fn filter_valid_rec_certs(
    module: &ZirModule,
    interner: &Interner,
    candidates: Vec<TerminationCert>,
) -> Vec<TerminationCert> {
    if candidates.is_empty()
        || verify_termination_certs_against_zir(&candidates, module, interner).is_ok()
    {
        return candidates;
    }
    let mut kept = Vec::with_capacity(candidates.len());
    for tc in candidates {
        kept.push(tc);
        if verify_termination_certs_against_zir(&kept, module, interner).is_err() {
            kept.pop();
        }
    }
    kept
}

fn index_unique_funcs_by_name<'a>(
    module: &ZirModule,
    interner: &'a Interner,
) -> FastHashMap<&'a str, Option<(FuncId, usize)>> {
    let mut map: FastHashMap<&'a str, Option<(FuncId, usize)>> = FastHashMap::default();
    for (fid, func) in module.funcs.iter_enumerated() {
        if let Some(name) = interner.resolve(func.name) {
            let arity = module.regions.get(func.body).map_or(0, |r| r.params.len());
            map.entry(name)
                .and_modify(|slot| *slot = None)
                .or_insert(Some((fid, arity)));
        }
    }
    map
}

fn mark_needed_sccs<'a>(
    rec_effects: &'a RecEffectsTable,
    unique_by_name: &FastHashMap<&'a str, Option<(FuncId, usize)>>,
    needed: &mut FastHashSet<&'a str>,
) -> Vec<bool> {
    let mut include = vec![false; rec_effects.sccs.len()];
    for (idx, scc) in rec_effects.sccs.iter().enumerate().rev() {
        let (Some(_), Some(tc)) = (&scc.report, &scc.cert) else {
            continue;
        };
        if !tc
            .scc
            .members
            .iter()
            .any(|m| needed.contains(m.name.as_str()))
        {
            continue;
        }
        let all_match = tc.scc.members.iter().all(|m| {
            matches!(
                unique_by_name.get(m.name.as_str()).copied().flatten(),
                Some((_, arity)) if arity == m.param_count as usize
            )
        });
        if all_match {
            include[idx] = true;
            for m in &tc.scc.members {
                for ext in &m.external_callees {
                    needed.insert(ext.name.as_str());
                }
            }
        }
    }
    include
}

fn find_recursive_funcs(module: &ZirModule) -> FastHashSet<FuncId> {
    let n = module.funcs.len();
    if n == 0 {
        return FastHashSet::default();
    }
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut has_self = vec![false; n];
    let mut work: Vec<RegionId> = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        let src = fid.0 as usize;
        scan_func_calls(
            module,
            src,
            func.body,
            n,
            &mut work,
            &mut adj[src],
            &mut has_self,
        );
    }
    tarjan_recursive_funcs(&adj, &has_self)
}

fn tarjan_recursive_funcs(adj: &[Vec<usize>], has_self: &[bool]) -> FastHashSet<FuncId> {
    let n = adj.len();
    let mut index_of = vec![u32::MAX; n];
    let mut low = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut dfs_stack: Vec<(usize, usize)> = Vec::new();
    let mut next_idx: u32 = 0;
    let mut rec = FastHashSet::default();
    for start in 0..n {
        if index_of[start] != u32::MAX {
            continue;
        }
        index_of[start] = next_idx;
        low[start] = next_idx;
        next_idx += 1;
        on_stack[start] = true;
        tarjan_stack.push(start);
        dfs_stack.push((start, 0));
        while let Some((u, edge_i)) = dfs_stack.last_mut() {
            let u = *u;
            if *edge_i < adj[u].len() {
                let v = adj[u][*edge_i];
                *edge_i += 1;
                if index_of[v] == u32::MAX {
                    index_of[v] = next_idx;
                    low[v] = next_idx;
                    next_idx += 1;
                    on_stack[v] = true;
                    tarjan_stack.push(v);
                    dfs_stack.push((v, 0));
                } else if on_stack[v] {
                    low[u] = low[u].min(index_of[v]);
                }
            } else {
                dfs_stack.pop();
                if let Some(&(parent, _)) = dfs_stack.last() {
                    low[parent] = low[parent].min(low[u]);
                }
                if low[u] == index_of[u] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == u {
                            break;
                        }
                    }
                    if comp.len() > 1 || (comp.len() == 1 && has_self[comp[0]]) {
                        for w in comp {
                            if let Ok(raw) = u32::try_from(w) {
                                rec.insert(FuncId(raw));
                            }
                        }
                    }
                }
            }
        }
    }
    rec
}

fn scan_func_calls(
    module: &ZirModule,
    src: usize,
    root: RegionId,
    func_count: usize,
    work: &mut Vec<RegionId>,
    out_edges: &mut Vec<usize>,
    has_self: &mut [bool],
) {
    work.clear();
    work.push(root);
    let mut seen: FastHashSet<RegionId> = FastHashSet::default();
    while let Some(rid) = work.pop() {
        if !seen.insert(rid) {
            continue;
        }
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } if (callee.0 as usize) < func_count => {
                    let dst = callee.0 as usize;
                    out_edges.push(dst);
                    if dst == src {
                        has_self[src] = true;
                    }
                }
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => {
                    if let Some(brs) = module.gamma_branches(branches) {
                        work.extend_from_slice(brs);
                    }
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => work.push(body),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    work.push(body);
                    if let Some(arm_slice) = module.else_arms(arms) {
                        for arm in arm_slice {
                            work.push(arm.handler);
                        }
                    }
                    if let Some(def_r) = default_arm {
                        work.push(def_r);
                    }
                }
                _ => {}
            }
        }
    }
}

/// Returns `DagSchedule` chunk [`RegionId`]s in Kahn topological execution order
/// so producer chunks are ranked strictly before consumer chunks (`O(C + E)`).
pub(crate) fn topo_ordered_dag_chunks(
    module: &ZirModule,
    chunks: zed_zir::IdSpan,
    schedule_idx: u32,
) -> Vec<RegionId> {
    let raw = module.dag_schedule_chunks(chunks).unwrap_or(&[]);
    let n = raw.len();
    if let Some(plan) = module.dag_schedule_plan(schedule_idx)
        && n > 1
        && plan.chunks.len() == n
    {
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut indeg = vec![0usize; n];
        for e in &plan.edges {
            let (u, v) = (e.from_chunk as usize, e.to_chunk as usize);
            if u < n && v < n && u != v {
                adj[u].push(v);
                indeg[v] += 1;
            }
        }
        let mut queue: std::collections::VecDeque<usize> =
            (0..n).filter(|&i| indeg[i] == 0).collect();
        let mut out = Vec::with_capacity(n);
        while let Some(u) = queue.pop_front() {
            out.push(raw[u]);
            for &v in &adj[u] {
                indeg[v] = indeg[v].saturating_sub(1);
                if indeg[v] == 0 {
                    queue.push_back(v);
                }
            }
        }
        if out.len() == n {
            return out;
        }
    }
    raw.to_vec()
}

fn resolve_const_u64(module: &ZirModule, vid: ValueId) -> Option<u64> {
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    match module.consts.get(cid)? {
        ConstVal::Int(i) => u64::try_from(i.to_i128()?).ok(),
        _ => None,
    }
}

/// Extracts Tier-2 disjoint-write witnesses strictly for live reachable
/// `ThetaBody` regions whose keyed collection updates target distinct constant keys.
pub(crate) fn extract_disjoint_write_witnesses(
    module: &mut ZirModule,
    theta_bodies: &[RegionId],
    rank_idx: &FastHashMap<ValueId, usize>,
    claimed: &mut FastHashSet<ValueId>,
    out: &mut Vec<DisjointWriteWitness>,
) {
    let live_theta_bodies: FastHashSet<RegionId> = theta_bodies
        .iter()
        .copied()
        .filter(|&rid| {
            module
                .regions
                .get(rid)
                .is_some_and(|r| r.kind == RegionKind::ThetaBody)
        })
        .collect();
    if live_theta_bodies.is_empty() {
        return;
    }
    let (mut per_region, region_order) = collect_region_const_writes(module, &live_theta_bodies);
    for rid in region_order {
        let Some(Some((mut keys, target_value))) = per_region.remove(&rid) else {
            continue;
        };
        keys.sort_unstable();
        let valid_target = module
            .values
            .get(target_value)
            .is_some_and(|v| v.region == rid);
        if keys.len() < 2
            || keys.windows(2).any(|w| w[0] == w[1])
            || claimed.contains(&target_value)
            || !valid_target
        {
            continue;
        }
        if let Some(&r_pos) = rank_idx.get(&target_value) {
            let witness_id = u32::try_from(out.len()).unwrap_or(u32::MAX);
            module.ddg_ranks[r_pos].edge_rank = DdgEdgeRank::Tier2DisjointWrite { witness_id };
            claimed.insert(target_value);
            out.push(DisjointWriteWitness {
                witness_id,
                target_value,
                region: rid,
                partition_keys: keys,
            });
        }
    }
}

type RegionConstWrites = (
    FastHashMap<RegionId, Option<(Vec<u64>, ValueId)>>,
    Vec<RegionId>,
);

fn collect_region_const_writes(
    module: &ZirModule,
    live_theta_bodies: &FastHashSet<RegionId>,
) -> RegionConstWrites {
    let mut per_region: FastHashMap<RegionId, Option<(Vec<u64>, ValueId)>> = FastHashMap::default();
    let mut region_order: Vec<RegionId> = Vec::new();
    for (nid, node) in module.nodes.iter_enumerated() {
        let NodeKind::Prim(op) = node.kind else {
            continue;
        };
        if !live_theta_bodies.contains(&node.region) {
            continue;
        }
        if op == PrimOp::WriteHoleSlot {
            per_region.insert(node.region, None);
            continue;
        }
        if !matches!(
            op,
            PrimOp::ArraySet
                | PrimOp::MapSet
                | PrimOp::MapRemove
                | PrimOp::SetInsert
                | PrimOp::SetRemove
        ) {
            continue;
        }
        let key = module
            .node_inputs(nid)
            .and_then(|ins| ins.get(1).copied())
            .and_then(|kv| resolve_const_u64(module, kv));
        let target = module
            .node_outputs(nid)
            .and_then(|outs| outs.first().copied());
        let entry = per_region.entry(node.region).or_insert_with(|| {
            region_order.push(node.region);
            Some((Vec::new(), ValueId(0)))
        });
        match (entry, key, target) {
            (Some((keys, last_v)), Some(k), Some(tv)) => {
                keys.push(k);
                *last_v = tv;
            }
            (slot, _, _) => *slot = None,
        }
    }
    (per_region, region_order)
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{
        ConstVal, DagChunkEdge, DagChunkMeta, DagSchedulePlan, EdgeFact, ForkMode, IdSpan,
        ModuleBuilder, NodeId, ParamSpec, RegionKind, WorkQuantum, ZirType,
    };

    #[test]
    fn topo_ordered_dag_chunks_respects_plan_edges_and_fallback() {
        let (mut it, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
        let int_f = EdgeFact::typed(ZirType::Int);
        let (_, root, _) = b
            .begin_function(it.intern("f"), &[ParamSpec::new(int_f.clone())], true, sp)
            .expect("fn");
        let (r0, _) = b.create_region(RegionKind::DagChunk, &[]).expect("r0");
        let (r1, _) = b.create_region(RegionKind::DagChunk, &[]).expect("r1");
        for (r, n) in [(r0, 1), (r1, 2), (root, 0)] {
            let (_, c) = b
                .emit_const(r, ConstVal::Int(zed_num::Int::from(n)), int_f.clone(), sp)
                .expect("c");
            b.set_region_results(r, &[c]).expect("rr");
        }
        let mut m = b.finish();
        let start = u32::try_from(m.region_pool.len()).expect("start");
        m.region_pool.extend_from_slice(&[r0, r1]);
        let span = IdSpan { start, len: 2 };
        let sched_idx = u32::try_from(m.dag_schedules.len()).expect("idx");
        let mk = |region| DagChunkMeta {
            region,
            quantum: WorkQuantum::ZERO,
            heft_rank: 0,
            lpt_rank: 0,
            heft_lane: 0,
            input_sources: Vec::new(),
            result_count: 1,
        };
        m.dag_schedules.push(DagSchedulePlan {
            node: NodeId(0),
            fork_mode: ForkMode::Inline,
            chunks: vec![mk(r0), mk(r1)],
            edges: vec![DagChunkEdge {
                from_chunk: 1,
                to_chunk: 0,
            }],
            output_sources: Vec::new(),
        });
        assert_eq!(topo_ordered_dag_chunks(&m, span, sched_idx), vec![r1, r0]);
        assert_eq!(topo_ordered_dag_chunks(&m, span, u32::MAX), vec![r0, r1]);
    }
}
