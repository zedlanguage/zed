//! Contractivity and monotone-in-emptiness validation for recursive `mu`-types
//! and mutually recursive groups (`design/04-01 §2.3 item 1`).
//!
//! All walks are strictly iterative (`O(V + E)`, zero native recursion).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::empty::EmptyEngine;
use crate::error::MuError;
use crate::mu::push_all_children;

/// Returns `true` iff `MuVar(0)` is guarded by a value constructor along every
/// unguarded Boolean/`Mu` path of `body`.
#[must_use]
pub(crate) fn is_contractive_mu(arena: &TypeArena, body: TypeId) -> bool {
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
            TypeNode::MuVar(idx) if *idx == depth => return false,
            TypeNode::Mu { body: inner, .. } => stack.push((*inner, depth.saturating_add(1))),
            TypeNode::Union(items) | TypeNode::Inter(items) => {
                for &c in items.iter() {
                    stack.push((c, depth));
                }
            }
            TypeNode::Neg(inner) => stack.push((*inner, depth)),
            TypeNode::Diff(lhs, rhs) => {
                stack.push((*lhs, depth));
                stack.push((*rhs, depth));
            }
            // Any value constructor (`AtomPayload`, `Tuple`, `Record`, `Fn`,
            // `Array`, `Set`, `Morphism`, `Range`, scalars) guards the variable.
            _ => {}
        }
    }
    true
}

/// Validates a single recursive `mu`-type body for contractivity and
/// monotone-in-emptiness (`design/04-01 §2.3 item 1`).
pub fn validate_mu(arena: &TypeArena, body: TypeId) -> Result<(), MuError> {
    if !is_contractive_mu(arena, body) {
        return Err(MuError::NonContractive {
            detail: "recursive variable appears unguarded outside a value constructor".to_owned(),
        });
    }
    check_monotone_emptiness_in_body(arena, body, 1)
}

/// Validates a mutually recursive group of `k` equations (`MuVar(i)` refers to
/// `defs[i]`) for non-emptiness, variable bounds, contractivity (no unguarded
/// cycle), and monotone-in-emptiness across the entire group.
pub fn validate_mu_group(
    arena: &TypeArena,
    defs: &[(Option<SymId>, TypeId)],
) -> Result<(), MuError> {
    if defs.is_empty() {
        return Err(MuError::UnboundMuVar {
            detail: "mutually recursive type group must contain at least one definition".to_owned(),
        });
    }
    let group_len = u32::try_from(defs.len()).unwrap_or(u32::MAX);
    for (idx, &(_, body)) in defs.iter().enumerate() {
        let free = arena.mu_free_depth(body);
        if free > group_len {
            return Err(MuError::UnboundMuVar {
                detail: format!(
                    "definition {idx} references MuVar({}) outside group size {group_len}",
                    free - 1
                ),
            });
        }
    }
    let unguarded = collect_unguarded_group_edges(arena, defs);
    if has_directed_cycle(&unguarded) {
        return Err(MuError::NonContractive {
            detail: "mutually recursive definitions form an unguarded cycle".to_owned(),
        });
    }
    for &(_, body) in defs {
        check_monotone_emptiness_in_body(arena, body, group_len)?;
    }
    Ok(())
}

pub(crate) fn collect_unguarded_group_edges(
    arena: &TypeArena,
    defs: &[(Option<SymId>, TypeId)],
) -> Vec<Vec<usize>> {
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
                TypeNode::Union(items) | TypeNode::Inter(items) => {
                    for &c in items.iter() {
                        stack.push((c, depth));
                    }
                }
                TypeNode::Neg(inner) => stack.push((*inner, depth)),
                TypeNode::Diff(lhs, rhs) => {
                    stack.push((*lhs, depth));
                    stack.push((*rhs, depth));
                }
                _ => {}
            }
        }
    }
    adj
}

fn has_directed_cycle(adj: &[Vec<usize>]) -> bool {
    let n = adj.len();
    let mut indeg = vec![0usize; n];
    for edges in adj {
        for &dst in edges {
            indeg[dst] += 1;
        }
    }
    let mut queue: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut visited = 0usize;
    while let Some(u) = queue.pop() {
        visited += 1;
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                queue.push(v);
            }
        }
    }
    visited < n
}

/// Checks conservative monotone-in-emptiness (`design/04-01 §2.3 item 1`):
/// no group variable (`outer < group_len`) may occur under `!`, RHS of `\`,
/// contravariantly inside any `Inter` or `Diff` (preventing Russell-paradox
/// arrow/morphism intersections such as `(P -> #a) & (P -> #b)`), or inside
/// the guaranteed domain of a function/morphism whose codomain is empty or
/// reaches the recursive group (or whose morphism is `finite` or lacks
/// matching permission).
fn check_monotone_emptiness_in_body(
    arena: &TypeArena,
    body: TypeId,
    group_len: u32,
) -> Result<(), MuError> {
    let mut stack = vec![(body, 0u32, false)];
    let mut visited: FastHashSet<(TypeId, u32, bool)> = FastHashSet::default();
    let mut reach_memo: FastHashMap<(TypeId, u32), bool> = FastHashMap::default();
    let mut child_buf: Vec<(TypeId, u32)> = Vec::new();
    while let Some((id, depth, under_meet)) = stack.pop() {
        if !reaches_group_var_memo(arena, id, depth, group_len, &mut reach_memo)
            || !visited.insert((id, depth, under_meet))
        {
            continue;
        }
        let Some(node) = arena.get(id) else {
            continue;
        };
        step_monotone_node(
            arena,
            node,
            (depth, group_len, under_meet),
            &mut reach_memo,
            &mut child_buf,
            &mut stack,
        )?;
    }
    Ok(())
}

fn step_monotone_node(
    arena: &TypeArena,
    node: &TypeNode,
    (depth, group_len, under_meet): (u32, u32, bool),
    reach_memo: &mut FastHashMap<(TypeId, u32), bool>,
    child_buf: &mut Vec<(TypeId, u32)>,
    stack: &mut Vec<(TypeId, u32, bool)>,
) -> Result<(), MuError> {
    match node {
        TypeNode::Neg(inner) => {
            if reaches_group_var_memo(arena, *inner, depth, group_len, reach_memo) {
                return Err(MuError::NonMonotoneEmptiness {
                    detail: "recursive variable appears under complement `!`".to_owned(),
                });
            }
        }
        TypeNode::Diff(lhs, rhs) => {
            if reaches_group_var_memo(arena, *rhs, depth, group_len, reach_memo) {
                return Err(MuError::NonMonotoneEmptiness {
                    detail: "recursive variable appears on the right-hand side of `\\`".to_owned(),
                });
            }
            stack.push((*lhs, depth, true));
        }
        TypeNode::Inter(items) => stack.extend(items.iter().map(|&c| (c, depth, true))),
        TypeNode::Fn { params, ret } => {
            check_fn_monotone(
                arena, params, *ret, depth, group_len, under_meet, reach_memo,
            )?;
            stack.push((*ret, depth, under_meet));
            stack.extend(params.iter().map(|&p| (p, depth, under_meet)));
        }
        TypeNode::Morphism {
            guarantee,
            permission,
            val,
            finite,
        } => {
            let parts = (*guarantee, *permission, *val, *finite);
            check_morphism_monotone(arena, parts, depth, group_len, under_meet, reach_memo)?;
            stack.extend([
                (*guarantee, depth, under_meet),
                (*permission, depth, under_meet),
                (*val, depth, under_meet),
            ]);
        }
        TypeNode::BiMap { key, val, total } => {
            check_bimap_monotone(
                arena,
                (*key, *val, *total),
                depth,
                group_len,
                under_meet,
                reach_memo,
            )?;
            stack.extend([(*key, depth, under_meet), (*val, depth, under_meet)]);
        }
        TypeNode::Mu { body: inner, .. } => {
            stack.push((*inner, depth.saturating_add(1), under_meet))
        }
        _ => {
            child_buf.clear();
            push_all_children(node, depth, child_buf);
            stack.extend(child_buf.drain(..).map(|(c, d)| (c, d, under_meet)));
        }
    }
    Ok(())
}

fn check_bimap_monotone(
    arena: &TypeArena,
    (key, val, total): (TypeId, TypeId, bool),
    depth: u32,
    group_len: u32,
    under_meet: bool,
    reach_memo: &mut FastHashMap<(TypeId, u32), bool>,
) -> Result<(), MuError> {
    let g_fwd = if total { key } else { arena.never };
    check_morphism_monotone(
        arena,
        (g_fwd, key, val, true),
        depth,
        group_len,
        under_meet,
        reach_memo,
    )?;
    if total {
        // Total `K <-> V` is also contravariant in `V` via `inv_guarantee = V`.
        check_morphism_monotone(
            arena,
            (val, val, key, true),
            depth,
            group_len,
            under_meet,
            reach_memo,
        )?;
    }
    Ok(())
}

fn check_fn_monotone(
    arena: &TypeArena,
    params: &[TypeId],
    ret: TypeId,
    depth: u32,
    group_len: u32,
    under_meet: bool,
    reach_memo: &mut FastHashMap<(TypeId, u32), bool>,
) -> Result<(), MuError> {
    if !params
        .iter()
        .any(|&p| reaches_group_var_memo(arena, p, depth, group_len, reach_memo))
    {
        return Ok(());
    }
    if under_meet {
        return Err(MuError::NonMonotoneEmptiness {
            detail:
                "recursive variable appears contravariantly in function parameter under intersection or difference"
                    .to_owned(),
        });
    }
    check_codomain_inhabited_non_group(arena, ret, depth, group_len, reach_memo)
}

fn check_morphism_monotone(
    arena: &TypeArena,
    (guarantee, permission, val, finite): (TypeId, TypeId, TypeId, bool),
    depth: u32,
    group_len: u32,
    under_meet: bool,
    reach_memo: &mut FastHashMap<(TypeId, u32), bool>,
) -> Result<(), MuError> {
    if !reaches_group_var_memo(arena, guarantee, depth, group_len, reach_memo) {
        return Ok(());
    }
    if under_meet {
        return Err(MuError::NonMonotoneEmptiness {
            detail:
                "recursive variable appears in morphism guarantee under intersection or difference"
                    .to_owned(),
        });
    }
    if finite {
        return Err(MuError::NonMonotoneEmptiness {
            detail: "recursive variable appears in guaranteed domain of finite morphism".to_owned(),
        });
    }
    check_codomain_inhabited_non_group(arena, val, depth, group_len, reach_memo)?;
    if permission != arena.any && guarantee != permission {
        return Err(MuError::NonMonotoneEmptiness {
            detail: "recursive variable in morphism guarantee without matching permission"
                .to_owned(),
        });
    }
    Ok(())
}

fn check_codomain_inhabited_non_group(
    arena: &TypeArena,
    cod: TypeId,
    depth: u32,
    group_len: u32,
    reach_memo: &mut FastHashMap<(TypeId, u32), bool>,
) -> Result<(), MuError> {
    if reaches_group_var_memo(arena, cod, depth, group_len, reach_memo) {
        return Err(MuError::NonMonotoneEmptiness {
            detail: "recursive variable appears in guaranteed domain of arrow/morphism whose codomain reaches the same recursive group"
                .to_owned(),
        });
    }
    if arena.mu_free_depth(cod) != 0 {
        return Err(MuError::NonMonotoneEmptiness {
            detail: "recursive variable appears in guaranteed domain of arrow/morphism with open codomain referencing an outer binder"
                .to_owned(),
        });
    }
    if cod == arena.never {
        return Err(MuError::NonMonotoneEmptiness {
            detail: "recursive variable appears in guaranteed domain of arrow/morphism with empty codomain"
                .to_owned(),
        });
    }
    let mut engine = EmptyEngine::new(arena);
    if engine.is_empty(cod)? {
        return Err(MuError::NonMonotoneEmptiness {
            detail: "recursive variable appears in guaranteed domain of arrow/morphism with empty codomain"
                .to_owned(),
        });
    }
    Ok(())
}

/// Returns `true` iff `root` contains a free `MuVar(idx)` satisfying
/// `depth <= idx < depth + group_len` in `O(1)` when `free_depth <= depth + group_len`
/// and amortized `O(V + E)` via post-order memoization otherwise.
fn reaches_group_var_memo(
    arena: &TypeArena,
    root: TypeId,
    depth: u32,
    group_len: u32,
    memo: &mut FastHashMap<(TypeId, u32), bool>,
) -> bool {
    let free = arena.mu_free_depth(root);
    if free <= depth {
        return false;
    }
    if free <= depth.saturating_add(group_len) {
        return true;
    }
    if let Some(&cached) = memo.get(&(root, depth)) {
        return cached;
    }
    enum Step {
        Enter(TypeId, u32),
        Finish(TypeId, u32, usize),
    }
    let mut work = vec![Step::Enter(root, depth)];
    let mut vals: Vec<bool> = Vec::new();
    let mut child_buf: Vec<(TypeId, u32)> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Finish(id, d, count) => {
                let start = vals.len().saturating_sub(count);
                let hit = vals.drain(start..).any(|b| b);
                memo.insert((id, d), hit);
                vals.push(hit);
            }
            Step::Enter(id, d) => {
                let fd = arena.mu_free_depth(id);
                if fd <= d {
                    vals.push(false);
                    continue;
                }
                if fd <= d.saturating_add(group_len) {
                    vals.push(true);
                    continue;
                }
                if let Some(&cached) = memo.get(&(id, d)) {
                    vals.push(cached);
                    continue;
                }
                match arena.get(id) {
                    None => vals.push(false),
                    Some(TypeNode::MuVar(idx)) => {
                        let hit = *idx >= d && (*idx - d) < group_len;
                        memo.insert((id, d), hit);
                        vals.push(hit);
                    }
                    Some(TypeNode::Mu { body, .. }) => {
                        work.push(Step::Finish(id, d, 1));
                        work.push(Step::Enter(*body, d.saturating_add(1)));
                    }
                    Some(node) => {
                        child_buf.clear();
                        push_all_children(node, d, &mut child_buf);
                        work.push(Step::Finish(id, d, child_buf.len()));
                        for (cid, cd) in child_buf.drain(..).rev() {
                            work.push(Step::Enter(cid, cd));
                        }
                    }
                }
            }
        }
    }
    vals.pop().unwrap_or(false)
}
