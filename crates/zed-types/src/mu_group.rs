//! Tarjan SCC decomposition and Bekič simultaneous-`mu` elimination lowering
//! finite mutually recursive type groups into closed contractive `TypeNode::Mu`
//! types (`R4-02a/mu-types`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::error::{MuError, TypeRefusal};
use crate::mu::{
    VarRewrite, drain_pending_mu_unfoldings, has_free_mu_var, push_all_children, rewrite_mu_vars,
};

/// Deterministic node-growth budget per mutual SCC during Bekič elimination so
/// pathological dense `K_m` mutual recursion cliques refuse cleanly in
/// polynomial time rather than blowing up exponentially.
const MAX_SCC_LOWER_BUDGET: usize = 32_768;

/// Lowers a validated mutually recursive group of `k` definitions (`MuVar(i)`
/// refers to `defs[i]`) into `k` closed contractive `TypeId`s.
pub(crate) fn lower_mu_group(
    arena: &mut TypeArena,
    defs: &[(Option<SymId>, TypeId)],
) -> Result<Vec<TypeId>, MuError> {
    let n = defs.len();
    let adj = build_full_dep_graph(arena, defs);
    let sccs = tarjan_sccs_topo(&adj);
    let mut resolved: Vec<Option<TypeId>> = vec![None; n];
    let mut pending = Vec::new();

    for scc in sccs {
        if scc.len() == 1 {
            let idx = scc[0];
            let has_self = adj[idx].contains(&idx);
            let ty = lower_singleton_scc(arena, defs, idx, has_self, &resolved, &mut pending)?;
            resolved[idx] = Some(ty);
        } else {
            lower_mutual_scc(arena, defs, &scc, &mut resolved, &mut pending)?;
        }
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
    pending: &mut Vec<TypeId>,
) -> Result<TypeId, MuError> {
    let (name, raw_body) = defs[idx];
    let subst_body = rewrite_mu_vars(arena, raw_body, VarRewrite::SubstSlice(resolved), pending)?;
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
    pending: &mut Vec<TypeId>,
) -> Result<(), MuError> {
    let start_nodes = arena.len();
    let m = scc.len();
    let mut local_map: FastHashMap<u32, u32> = FastHashMap::default();
    for (local_idx, &global_idx) in scc.iter().enumerate() {
        local_map.insert(
            u32::try_from(global_idx).unwrap_or(u32::MAX),
            u32::try_from(local_idx).unwrap_or(u32::MAX),
        );
    }
    let mut eqs: Vec<(Option<SymId>, TypeId)> = Vec::with_capacity(m);
    for &global_idx in scc {
        let (name, raw_body) = defs[global_idx];
        let step1 = rewrite_mu_vars(arena, raw_body, VarRewrite::SubstSlice(resolved), pending)?;
        let step2 = rewrite_mu_vars(arena, step1, VarRewrite::RemapMap(&local_map), pending)?;
        eqs.push((name, step2));
    }

    // Bekič elimination: eliminate variables r = m - 1 down to 0.
    let mut partial: Vec<TypeId> = vec![arena.never; m];
    for r in (0..m).rev() {
        check_scc_budget(arena, start_nodes, m)?;
        let (name, body_r) = eqs[r];
        let sol_r = close_var_r(arena, name, body_r, r, pending)?;
        partial[r] = sol_r;
        if r > 0 {
            let mut subst = vec![None; m];
            subst[r] = Some(sol_r);
            for eq in eqs.iter_mut().take(r) {
                eq.1 = rewrite_mu_vars(arena, eq.1, VarRewrite::SubstSlice(&subst), pending)?;
            }
        }
    }

    // Back-substitute closed solutions forward from r = 0 up to m - 1 so every
    // member shares closed fixed-point `TypeId`s directly.
    let mut closed: Vec<Option<TypeId>> = vec![None; m];
    closed[0] = Some(partial[0]);
    for r in 1..m {
        check_scc_budget(arena, start_nodes, m)?;
        let c = rewrite_mu_vars(arena, partial[r], VarRewrite::SubstSlice(&closed), pending)?;
        closed[r] = Some(c);
    }
    for (local_idx, &global_idx) in scc.iter().enumerate() {
        resolved[global_idx] = closed[local_idx];
    }
    Ok(())
}

fn check_scc_budget(arena: &TypeArena, start_nodes: usize, m: usize) -> Result<(), MuError> {
    if arena.len().saturating_sub(start_nodes) > MAX_SCC_LOWER_BUDGET {
        return Err(MuError::Refusal(TypeRefusal::recursive_budget_exceeded(
            format!("mutual recursion SCC of {m} definitions exceeded node budget"),
        )));
    }
    Ok(())
}

/// Closes variable `r` in `body` (whose free variables are in `0..=r`),
/// returning a type whose free variables are strictly in `0..r`.
fn close_var_r(
    arena: &mut TypeArena,
    name: Option<SymId>,
    body: TypeId,
    r: usize,
    pending: &mut Vec<TypeId>,
) -> Result<TypeId, MuError> {
    let r_u32 = u32::try_from(r).unwrap_or(u32::MAX);
    if !has_free_mu_var(arena, body, r_u32) {
        return Ok(body);
    }
    // Map variable `r` -> `0` (innermost `Mu` binder) and `0..r` -> `1..=r`.
    let mut remap = Vec::with_capacity(r + 1);
    for i in 0..r {
        remap.push(u32::try_from(i + 1).unwrap_or(u32::MAX));
    }
    remap.push(0);
    let shifted_body = rewrite_mu_vars(arena, body, VarRewrite::Remap(&remap), pending)?;
    Ok(arena.try_intern_raw_node(
        TypeNode::Mu {
            name,
            body: shifted_body,
        },
        pending,
    )?)
}

fn build_full_dep_graph(arena: &TypeArena, defs: &[(Option<SymId>, TypeId)]) -> Vec<Vec<usize>> {
    let n = defs.len();
    let mut adj = vec![Vec::new(); n];
    for (src, &(_, body)) in defs.iter().enumerate() {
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
                    if target < n && !adj[src].contains(&target) {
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
