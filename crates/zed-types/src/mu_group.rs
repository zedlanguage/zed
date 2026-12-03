//! Tarjan SCC decomposition and `O(|G|)` graph-backed mutual-SCC lowering
//! converting finite mutually recursive type groups into closed contractive
//! `TypeNode::Mu` types without exponential Bekic expansion (`R4-02a/mu-types`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::CarrierMask;
use crate::error::MuError;
use crate::mu::{
    MuGroupData, MuGroupEqs, VarRewrite, compute_mu_carriers_with_vars,
    drain_pending_mu_unfoldings, push_all_children, rewrite_mu_vars,
};
use crate::mu_analysis::compute_scc_analysis;
use crate::mu_check::collect_unguarded_group_edges;

/// Lowers a validated mutually recursive group of `k` definitions (`MuVar(i)`
/// refers to `defs[i]`) into `k` closed contractive `TypeId`s in `O(|G| log |G|)`.
pub(crate) fn lower_mu_group(
    arena: &mut TypeArena,
    defs: &[(Option<SymId>, TypeId)],
) -> Result<Vec<TypeId>, MuError> {
    let n = defs.len();
    let adj = build_full_dep_graph(arena, defs);
    let sccs = tarjan_sccs_topo(&adj);
    let mut resolved: Vec<Option<TypeId>> = vec![None; n];
    let mut pending = Vec::new();
    let mut has_resolved = false;

    for scc in sccs {
        if scc.len() == 1 {
            let idx = scc[0];
            let has_self = adj[idx].contains(&idx);
            let ty = lower_singleton_scc(
                arena,
                defs,
                idx,
                has_self,
                &resolved,
                has_resolved,
                &mut pending,
            )?;
            resolved[idx] = Some(ty);
        } else {
            lower_mutual_scc(arena, defs, &scc, &mut resolved, has_resolved, &mut pending)?;
        }
        has_resolved = true;
    }
    drain_pending_mu_unfoldings(arena, &mut pending)?;
    Ok(resolved
        .into_iter()
        .map(|opt| opt.unwrap_or(arena.never))
        .collect())
}

fn lower_singleton_scc(
    arena: &mut TypeArena,
    defs: &[(Option<SymId>, TypeId)],
    idx: usize,
    has_self: bool,
    resolved: &[Option<TypeId>],
    has_resolved: bool,
    pending: &mut Vec<TypeId>,
) -> Result<TypeId, MuError> {
    let (name, raw_body) = defs[idx];
    let subst_body = if has_resolved {
        rewrite_mu_vars(arena, raw_body, VarRewrite::SubstSlice(resolved), pending)?
    } else {
        raw_body
    };
    if !has_self {
        return Ok(subst_body);
    }
    let idx_u32 = u32::try_from(idx).unwrap_or(u32::MAX);
    let body = if idx_u32 == 0 {
        subst_body
    } else {
        rewrite_mu_vars(
            arena,
            subst_body,
            VarRewrite::RemapSingle {
                from: idx_u32,
                to: 0,
            },
            pending,
        )?
    };
    Ok(arena.try_intern_raw_node(TypeNode::Mu { name, body }, pending)?)
}

fn lower_mutual_scc(
    arena: &mut TypeArena,
    defs: &[(Option<SymId>, TypeId)],
    scc: &[usize],
    resolved: &mut [Option<TypeId>],
    has_resolved: bool,
    pending: &mut Vec<TypeId>,
) -> Result<(), MuError> {
    let m = scc.len();
    let local_eqs = build_local_scc_eqs(arena, defs, scc, resolved, has_resolved, pending)?;
    if let Some(&gid) = arena.mu_group_table.get(&local_eqs) {
        let members = arena.mu_groups[gid as usize].members.clone();
        for (local_idx, &global_idx) in scc.iter().enumerate() {
            resolved[global_idx] = Some(members[local_idx]);
        }
        return Ok(());
    }

    let member_carriers = compute_scc_carriers(arena, &local_eqs);
    let (has_neg_occ, fold_eligible) = compute_scc_analysis(arena, &local_eqs);
    let scc_summary = arena.union(local_eqs.iter().map(|&(_, b)| b));
    arena.check_capacity()?;

    let mut mu_ids = Vec::with_capacity(m);
    for (i, &(name, _)) in local_eqs.iter().enumerate() {
        let (carriers, full) = member_carriers[i];
        mu_ids.push(arena.alloc_mu_group_member(name, scc_summary, carriers, full)?);
    }
    let repls: Vec<Option<TypeId>> = mu_ids.iter().copied().map(Some).collect();
    let mut unfolded_bodies = Vec::with_capacity(m);
    for &(_, body) in &local_eqs {
        unfolded_bodies.push(rewrite_mu_vars(
            arena,
            body,
            VarRewrite::SubstSlice(&repls),
            pending,
        )?);
    }

    let gid = u32::try_from(arena.mu_groups.len()).unwrap_or(u32::MAX);
    for (local_idx, (&mu_id, unfolded)) in mu_ids.iter().zip(unfolded_bodies).enumerate() {
        arena.mu_unfolded.insert(mu_id, unfolded);
        arena
            .mu_member_of
            .insert(mu_id, (gid, u32::try_from(local_idx).unwrap_or(u32::MAX)));
        resolved[scc[local_idx]] = Some(mu_id);
    }
    arena.mu_group_table.insert(local_eqs.clone(), gid);
    arena.mu_groups.push(MuGroupData {
        eqs: local_eqs,
        members: mu_ids.into_boxed_slice(),
        has_neg_occ,
        fold_eligible,
    });
    Ok(())
}

fn build_local_scc_eqs(
    arena: &mut TypeArena,
    defs: &[(Option<SymId>, TypeId)],
    scc: &[usize],
    resolved: &[Option<TypeId>],
    has_resolved: bool,
    pending: &mut Vec<TypeId>,
) -> Result<MuGroupEqs, MuError> {
    let identity_scc = scc.iter().enumerate().all(|(l, &g)| l == g);
    enum LocalRemap {
        Identity,
        Dense(Vec<u32>),
        Sparse(FastHashMap<u32, u32>),
    }
    let remap = if identity_scc {
        LocalRemap::Identity
    } else if defs.len() <= scc.len().saturating_mul(2) {
        let mut table: Vec<u32> = (0..defs.len())
            .map(|i| u32::try_from(i).unwrap_or(u32::MAX))
            .collect();
        for (local_idx, &global_idx) in scc.iter().enumerate() {
            table[global_idx] = u32::try_from(local_idx).unwrap_or(u32::MAX);
        }
        LocalRemap::Dense(table)
    } else {
        let mut map: FastHashMap<u32, u32> = FastHashMap::default();
        for (local_idx, &global_idx) in scc.iter().enumerate() {
            map.insert(
                u32::try_from(global_idx).unwrap_or(u32::MAX),
                u32::try_from(local_idx).unwrap_or(u32::MAX),
            );
        }
        LocalRemap::Sparse(map)
    };
    let mut eqs = Vec::with_capacity(scc.len());
    for &global_idx in scc {
        let (name, raw_body) = defs[global_idx];
        let step1 = if has_resolved {
            rewrite_mu_vars(arena, raw_body, VarRewrite::SubstSlice(resolved), pending)?
        } else {
            raw_body
        };
        let step2 = match &remap {
            LocalRemap::Identity => step1,
            LocalRemap::Dense(table) => {
                rewrite_mu_vars(arena, step1, VarRewrite::Remap(table), pending)?
            }
            LocalRemap::Sparse(map) => {
                rewrite_mu_vars(arena, step1, VarRewrite::RemapMap(map), pending)?
            }
        };
        eqs.push((name, step2));
    }
    Ok(eqs.into_boxed_slice())
}

fn compute_scc_carriers(
    arena: &TypeArena,
    local_eqs: &[(Option<SymId>, TypeId)],
) -> Vec<(CarrierMask, CarrierMask)> {
    let m = local_eqs.len();
    let unguarded = collect_unguarded_group_edges(arena, local_eqs);
    let mut outdeg = vec![0usize; m];
    let mut rev_adj = vec![Vec::new(); m];
    for (u, edges) in unguarded.iter().enumerate() {
        outdeg[u] = edges.len();
        for &v in edges {
            rev_adj[v].push(u);
        }
    }
    let mut queue: Vec<usize> = (0..m).filter(|&u| outdeg[u] == 0).collect();
    let mut resolved_vars: Vec<Option<(CarrierMask, CarrierMask)>> = vec![None; m];
    while let Some(u) = queue.pop() {
        resolved_vars[u] = Some(compute_mu_carriers_with_vars(
            arena,
            local_eqs[u].1,
            &resolved_vars,
        ));
        for &parent in &rev_adj[u] {
            outdeg[parent] -= 1;
            if outdeg[parent] == 0 {
                queue.push(parent);
            }
        }
    }
    resolved_vars
        .into_iter()
        .map(|slot| slot.unwrap_or((CarrierMask::EMPTY, CarrierMask::EMPTY)))
        .collect()
}

fn build_full_dep_graph(arena: &TypeArena, defs: &[(Option<SymId>, TypeId)]) -> Vec<Vec<usize>> {
    let n = defs.len();
    let mut adj = vec![Vec::new(); n];
    let mut edge_seen: FastHashSet<usize> = FastHashSet::default();
    for (src, &(_, body)) in defs.iter().enumerate() {
        edge_seen.clear();
        let mut stack = vec![(body, 0u32)];
        let mut visited: FastHashSet<(TypeId, u32)> = FastHashSet::default();
        while let Some((id, depth)) = stack.pop() {
            if arena.mu_free_depth(id) <= depth || !visited.insert((id, depth)) {
                continue;
            }
            let Some(node) = arena.get(id) else {
                continue;
            };
            match node {
                TypeNode::MuVar(idx) if *idx >= depth => {
                    let target = (*idx - depth) as usize;
                    if target < n && edge_seen.insert(target) {
                        adj[src].push(target);
                    }
                }
                TypeNode::Mu { body: inner, .. } => {
                    stack.push((*inner, depth.saturating_add(1)));
                }
                _ => push_all_children(node, depth, &mut stack),
            }
        }
    }
    adj
}

/// Iterative Tarjan SCC returning components in reverse topological order
/// (dependencies appear BEFORE dependents).
fn tarjan_sccs_topo(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = adj.len();
    let mut index_of = vec![u32::MAX; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack = Vec::new();
    let mut next_index = 0u32;
    let mut sccs = Vec::new();

    for start in 0..n {
        if index_of[start] != u32::MAX {
            continue;
        }
        let mut call_stack: Vec<(usize, usize)> = vec![(start, 0)];
        index_of[start] = next_index;
        lowlink[start] = next_index;
        next_index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;

        while let Some((u, ei)) = call_stack.last_mut() {
            let u_node = *u;
            if *ei < adj[u_node].len() {
                let v = adj[u_node][*ei];
                *ei += 1;
                if index_of[v] == u32::MAX {
                    index_of[v] = next_index;
                    lowlink[v] = next_index;
                    next_index += 1;
                    tarjan_stack.push(v);
                    on_stack[v] = true;
                    call_stack.push((v, 0));
                } else if on_stack[v] {
                    lowlink[u_node] = lowlink[u_node].min(index_of[v]);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[u_node]);
                }
                if lowlink[u_node] == index_of[u_node] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == u_node {
                            break;
                        }
                    }
                    comp.sort_unstable();
                    sccs.push(comp);
                }
            }
        }
    }
    sccs
}
