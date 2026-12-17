//! Regularity validation (`design/04-01 §2.3 item 1`), negative-occurrence
//! analysis (`design/03-04 §4.6`), and `.fold` eligibility (`design/04-01 §5.3`)
//! for recursive `mu`-types.
//!
//! All graph and type traversals are strictly iterative (`O(V + E)` Tarjan SCC
//! and DAG-memoized worklists, zero native recursion).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::coll_rules::is_finite_type;
use crate::error::MuError;
use crate::mu::push_all_children;

/// A single recursive call site `target(args...)` inside a parameterized
/// recursive type definition (`design/04-01 §2.3 item 1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecursiveApp {
    /// Zero-based index of the target definition inside the recursive group.
    pub target: usize,
    /// Type argument expressions passed to `target`, where the caller's formal
    /// type parameters are represented as `TypeNode::MuVar(0)..MuVar(arity - 1)`.
    pub args: Vec<TypeId>,
}

/// Descriptor for one parameterized recursive type definition used by
/// [`validate_regular_def`] and [`validate_regular_group`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecursiveParamDef {
    /// Optional human-readable name for diagnostic messages.
    pub name: Option<SymId>,
    /// Number of formal type parameters (`MuVar(0)..MuVar(param_count - 1)`).
    pub param_count: u32,
    /// Recursive call sites appearing anywhere in this definition's body.
    pub apps: Vec<RecursiveApp>,
}

/// Validates regularity (finite subtree closure) for a single parameterized
/// recursive type definition (`design/04-01 §2.3 item 1`).
pub fn validate_regular_def(arena: &TypeArena, def: &RecursiveParamDef) -> Result<(), MuError> {
    validate_regular_group(arena, std::slice::from_ref(def))
}

/// Validates regularity (finite subtree closure) across a mutually recursive
/// group of parameterized type definitions in `O(V + E)` via iterative Tarjan
/// SCC over the parameter-growth graph (`design/04-01 §2.3 item 1`).
///
/// Rejects non-regular polymorphic recursion such as
/// `type Nest(T) = #nil | #cons(T, Nest((T, T)))` where a recursive cycle wraps
/// a formal parameter inside a type constructor.
pub fn validate_regular_group(
    arena: &TypeArena,
    defs: &[RecursiveParamDef],
) -> Result<(), MuError> {
    let mut offsets = Vec::with_capacity(defs.len() + 1);
    let mut total_params = 0usize;
    for d in defs {
        offsets.push(total_params);
        total_params += d.param_count as usize;
    }
    offsets.push(total_params);
    if total_params == 0 {
        return Ok(());
    }
    let mut adj: Vec<Vec<(usize, bool)>> = vec![Vec::new(); total_params];
    for (src_def, def) in defs.iter().enumerate() {
        let src_base = offsets[src_def];
        for app in &def.apps {
            let Some(dst_def) = defs.get(app.target) else {
                return Err(MuError::UnboundMuVar {
                    detail: format!("recursive application targets unknown def {}", app.target),
                });
            };
            let dst_base = offsets[app.target];
            let arity = (dst_def.param_count as usize).min(app.args.len());
            for (dst_slot, &arg_ty) in app.args.iter().take(arity).enumerate() {
                add_param_flow_edges(
                    arena,
                    arg_ty,
                    def.param_count,
                    src_base,
                    dst_base + dst_slot,
                    &mut adj,
                );
            }
        }
    }
    if has_growing_cycle(&adj) {
        return Err(MuError::NonRegular {
            detail: "recursive type application grows a type parameter along a cycle (non-regular polymorphic recursion)"
                .to_owned(),
        });
    }
    Ok(())
}

fn add_param_flow_edges(
    arena: &TypeArena,
    arg_ty: TypeId,
    param_count: u32,
    src_base: usize,
    dst_node: usize,
    adj: &mut [Vec<(usize, bool)>],
) {
    if let Some(&TypeNode::MuVar(idx)) = arena.get(arg_ty)
        && idx < param_count
    {
        adj[src_base + idx as usize].push((dst_node, false));
        return;
    }
    if arena.mu_free_depth(arg_ty) == 0 {
        return;
    }
    let mut stack = vec![(arg_ty, 0u32)];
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
                let p = *idx - depth;
                if p < param_count {
                    adj[src_base + p as usize].push((dst_node, true));
                }
            }
            TypeNode::Mu { body, .. } => stack.push((*body, depth.saturating_add(1))),
            _ => push_all_children(node, depth, &mut stack),
        }
    }
}

/// Iterative Tarjan SCC detecting whether any directed cycle contains a `growing == true` edge.
fn has_growing_cycle(adj: &[Vec<(usize, bool)>]) -> bool {
    let n = adj.len();
    let mut index_of = vec![u32::MAX; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack = Vec::new();
    let mut comp_of = vec![usize::MAX; n];
    let mut next_index = 0u32;
    let mut comp_count = 0usize;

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
                let (v, _) = adj[u_node][*ei];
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
                    let cid = comp_count;
                    comp_count += 1;
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp_of[w] = cid;
                        if w == u_node {
                            break;
                        }
                    }
                }
            }
        }
    }
    for (u, edges) in adj.iter().enumerate() {
        for &(v, growing) in edges {
            if growing && comp_of[u] == comp_of[v] {
                return true;
            }
        }
    }
    false
}

/// Precomputes `(has_neg_occ, fold_eligible)` for a graph-backed mutual SCC
/// (`local_eqs` of length `m >= 2`, binding `MuVar(0..m)`) in `O(|G|)`.
pub(crate) fn compute_scc_analysis(
    arena: &TypeArena,
    local_eqs: &[(Option<SymId>, TypeId)],
) -> (bool, bool) {
    let m = u32::try_from(local_eqs.len()).unwrap_or(u32::MAX);
    let has_neg_occ = has_neg_occ_from_stack(
        arena,
        local_eqs.iter().map(|&(_, body)| (body, m)).collect(),
    );
    let max_depth = m.saturating_sub(1);
    let fold_eligible = is_fold_eligible_from_stack(
        arena,
        local_eqs
            .iter()
            .map(|&(_, body)| (body, max_depth))
            .collect(),
    );
    (has_neg_occ, fold_eligible)
}

/// Returns `true` iff any reachable recursive `Mu` type inside `ty` has a
/// negative (contravariant / non-strictly-positive) recursive occurrence across
/// records, tuples, atoms, both sides of arrows, collections, unions,
/// intersections, complements, and mutually recursive definitions
/// (`design/03-04 §4.6`).
#[must_use]
pub fn has_negative_recursive_occurrence(arena: &TypeArena, ty: TypeId) -> bool {
    if !arena.contains_mu(ty) {
        return false;
    }
    has_neg_occ_from_stack(arena, vec![(ty, 0)])
}

fn has_neg_occ_from_stack(arena: &TypeArena, mut stack: Vec<(TypeId, u32)>) -> bool {
    let mut best_seen: FastHashMap<TypeId, u32> = FastHashMap::default();
    while let Some((id, strict_pos)) = stack.pop() {
        let norm_sp = strict_pos.min(arena.mu_free_depth(id));
        if best_seen.get(&id).is_some_and(|&prev| prev <= norm_sp) {
            continue;
        }
        best_seen.insert(id, norm_sp);
        if let Some((gid, _)) = arena.mu_group_member(id) {
            if arena.mu_group_data(gid).is_some_and(|g| g.has_neg_occ) {
                return true;
            }
            continue;
        }
        let Some(node) = arena.get(id) else {
            continue;
        };
        match node {
            TypeNode::MuVar(idx) => {
                if *idx >= strict_pos {
                    return true;
                }
            }
            TypeNode::Mu { body, .. } => stack.push((*body, strict_pos.saturating_add(1))),
            TypeNode::Fn { params, ret } => {
                stack.push((*ret, strict_pos));
                for &p in params.iter() {
                    stack.push((p, 0));
                }
            }
            TypeNode::Morphism {
                guarantee,
                permission,
                val,
                ..
            } => {
                stack.push((*guarantee, 0));
                stack.push((*permission, strict_pos));
                stack.push((*val, strict_pos));
            }
            TypeNode::BiMap { key, val, total } => {
                let p = if *total { 0 } else { strict_pos };
                stack.push((*key, p));
                stack.push((*val, p));
            }
            TypeNode::Neg(inner) => stack.push((*inner, 0)),
            TypeNode::Diff(lhs, rhs) => {
                stack.push((*lhs, strict_pos));
                stack.push((*rhs, 0));
            }
            _ => push_all_children(node, strict_pos, &mut stack),
        }
    }
    false
}

/// Returns `true` iff `ty` is a regular recursive `Mu` type whose recursive
/// occurrences appear exclusively in strictly positive value positions
/// (union members, struct fields, tuple components, atom payloads, arrays, or
/// codomains of finite/type-enumerable morphisms — never in keys, sets,
/// function parameters, or complements) (`design/04-01 §5.3`).
#[must_use]
pub fn is_fold_eligible(arena: &TypeArena, ty: TypeId) -> bool {
    if let Some((gid, _)) = arena.mu_group_member(ty) {
        return arena.mu_group_data(gid).is_some_and(|g| g.fold_eligible);
    }
    let Some(&TypeNode::Mu { body, .. }) = arena.get(ty) else {
        return false;
    };
    is_fold_eligible_from_stack(arena, vec![(body, 0)])
}

fn is_fold_eligible_from_stack(arena: &TypeArena, mut stack: Vec<(TypeId, u32)>) -> bool {
    let mut visited: FastHashSet<(TypeId, u32)> = FastHashSet::default();
    let mut bound_memo: FastHashMap<(TypeId, u32), bool> = FastHashMap::default();
    while let Some((id, depth)) = stack.pop() {
        if arena.mu_free_depth(id) == 0 || !visited.insert((id, depth)) {
            continue;
        }
        let Some(node) = arena.get(id) else {
            continue;
        };
        match node {
            TypeNode::MuVar(_) => {}
            TypeNode::Mu { body: inner, .. } => stack.push((*inner, depth.saturating_add(1))),
            TypeNode::Union(items) | TypeNode::Tuple(items) => {
                for &c in items.iter() {
                    stack.push((c, depth));
                }
            }
            TypeNode::Record(rec) => {
                for f in &rec.fields {
                    stack.push((f.ty, depth));
                }
            }
            TypeNode::AtomPayload { payload, .. } | TypeNode::Array { elem: payload, .. } => {
                stack.push((*payload, depth));
            }
            TypeNode::Morphism {
                guarantee,
                permission,
                val,
                finite,
            } => {
                let bad_key = reaches_bound_var_memo(arena, *guarantee, depth, &mut bound_memo)
                    || reaches_bound_var_memo(arena, *permission, depth, &mut bound_memo);
                let enumerable = *finite || is_finite_type(arena, *permission);
                if bad_key
                    || (!enumerable && reaches_bound_var_memo(arena, *val, depth, &mut bound_memo))
                {
                    return false;
                }
                stack.push((*val, depth));
            }
            TypeNode::BiMap { key, val, .. } => {
                if reaches_bound_var_memo(arena, *key, depth, &mut bound_memo)
                    || reaches_bound_var_memo(arena, *val, depth, &mut bound_memo)
                {
                    return false;
                }
            }
            _ => {
                if reaches_bound_var_memo(arena, id, depth, &mut bound_memo) {
                    return false;
                }
            }
        }
    }
    true
}

fn reaches_bound_var_memo(
    arena: &TypeArena,
    root: TypeId,
    max_depth: u32,
    memo: &mut FastHashMap<(TypeId, u32), bool>,
) -> bool {
    let free = arena.mu_free_depth(root);
    if free == 0 {
        return false;
    }
    if free <= max_depth.saturating_add(1) {
        return true;
    }
    if let Some(&cached) = memo.get(&(root, max_depth)) {
        return cached;
    }
    enum Step {
        Enter(TypeId, u32),
        Finish(TypeId, u32, usize),
    }
    let mut work = vec![Step::Enter(root, max_depth)];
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
                if fd == 0 {
                    vals.push(false);
                    continue;
                }
                if fd <= d.saturating_add(1) {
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
                        let hit = *idx <= d;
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
