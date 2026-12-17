//! Contractive regular recursive `mu`-type constructors, cached 1-step
//! unfolding, and exact carrier-mask metadata (`design/04-01 §2.3`, `R4-02a`).
//!
//! All traversals are strictly iterative (explicit worklists, DAG-memoized,
//! zero native recursion, `#![forbid(unsafe_code)]`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::carrier::CarrierMask;
use crate::error::{MuError, TypeRefusal};
pub use crate::mu_analysis::{
    RecursiveApp, RecursiveParamDef, has_negative_recursive_occurrence, is_fold_eligible,
    validate_regular_def, validate_regular_group,
};
use crate::mu_check::is_contractive_mu;
pub use crate::mu_check::{validate_mu, validate_mu_group};
use crate::mu_group::lower_mu_group;
pub(crate) use crate::mu_subst::{VarRewrite, rewrite_mu_vars};
pub use crate::mu_subst::{shift_mu_vars, substitute_mu_var};

/// Canonical local equation slice `(name_hint, local_body)` for a mutual SCC.
pub(crate) type MuGroupEqs = Box<[(Option<SymId>, TypeId)]>;

/// Shared compact representation of a mutually recursive SCC (`m >= 2` types)
/// lowered in `O(|G|)` arena nodes without Bekic elimination.
#[derive(Clone, Debug)]
pub(crate) struct MuGroupData {
    /// Local equations `(name_hint, local_body)` where `MuVar(j)` (`0 <= j < m`)
    /// refers to `members[j]`.
    pub eqs: MuGroupEqs,
    /// Closed `TypeId` handle allocated for each SCC member `0..m`.
    pub members: Box<[TypeId]>,
    /// Precomputed `has_negative_recursive_occurrence` over this SCC.
    pub has_neg_occ: bool,
    /// Precomputed `is_fold_eligible` over this SCC.
    pub fold_eligible: bool,
}

/// Cached recursive-variable metadata stored per [`TypeId`] in [`TypeArena`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct MuMeta {
    /// Strict upper bound on free de Bruijn variable indices (`0` iff closed).
    pub free_depth: u32,
    /// `true` iff this node is or transitively contains a [`TypeNode::Mu`].
    pub contains_mu: bool,
    /// `true` iff this node is or transitively contains a non-contractive/raw [`TypeNode::Mu`].
    pub has_raw_mu: bool,
}

impl MuMeta {
    const CLOSED: Self = Self {
        free_depth: 0,
        contains_mu: false,
        has_raw_mu: false,
    };

    const fn join(self, other: Self) -> Self {
        Self {
            free_depth: if self.free_depth >= other.free_depth {
                self.free_depth
            } else {
                other.free_depth
            },
            contains_mu: self.contains_mu || other.contains_mu,
            has_raw_mu: self.has_raw_mu || other.has_raw_mu,
        }
    }
}

/// Computes `O(arity)` recursive metadata for a newly interned [`TypeNode`].
pub(crate) fn compute_mu_meta(arena: &TypeArena, node: &TypeNode) -> MuMeta {
    match node {
        TypeNode::MuVar(idx) => MuMeta {
            free_depth: idx.saturating_add(1),
            contains_mu: false,
            has_raw_mu: false,
        },
        TypeNode::Mu { body, .. } => {
            let inner = arena.mu_meta_of(*body);
            MuMeta {
                free_depth: inner.free_depth.saturating_sub(1),
                contains_mu: true,
                has_raw_mu: inner.has_raw_mu,
            }
        }
        TypeNode::AtomPayload { payload, .. }
        | TypeNode::Array { elem: payload, .. }
        | TypeNode::Set(payload)
        | TypeNode::Range { elem: payload, .. }
        | TypeNode::Neg(payload) => arena.mu_meta_of(*payload),
        TypeNode::Diff(lhs, rhs) => arena.mu_meta_of(*lhs).join(arena.mu_meta_of(*rhs)),
        TypeNode::Tuple(items) | TypeNode::Union(items) | TypeNode::Inter(items) => items
            .iter()
            .fold(MuMeta::CLOSED, |acc, &id| acc.join(arena.mu_meta_of(id))),
        TypeNode::Record(rec) => rec
            .fields
            .iter()
            .fold(MuMeta::CLOSED, |acc, f| acc.join(arena.mu_meta_of(f.ty))),
        TypeNode::Fn { params, ret } => params.iter().fold(arena.mu_meta_of(*ret), |acc, &p| {
            acc.join(arena.mu_meta_of(p))
        }),
        TypeNode::Morphism {
            guarantee,
            permission,
            val,
            ..
        } => arena
            .mu_meta_of(*guarantee)
            .join(arena.mu_meta_of(*permission))
            .join(arena.mu_meta_of(*val)),
        TypeNode::BiMap { key, val, .. } => arena.mu_meta_of(*key).join(arena.mu_meta_of(*val)),
        _ => MuMeta::CLOSED,
    }
}

/// Computes exact `(carriers, full_carriers)` for `TypeNode::Mu { body, .. }`
/// iteratively along its top-level unguarded Boolean/`Mu` spine.
pub(crate) fn compute_mu_carriers_and_full(
    arena: &TypeArena,
    body: TypeId,
) -> (CarrierMask, CarrierMask) {
    compute_mu_carriers_with_vars(arena, body, &[])
}

enum MuCarrierStep {
    Enter(TypeId, u32),
    SaveMemo(TypeId, u32),
    Union(usize),
    Inter(usize),
    Neg,
    Diff,
}

fn enter_mu_carrier_node(
    arena: &TypeArena,
    id: TypeId,
    depth: u32,
    resolved_vars: &[Option<(CarrierMask, CarrierMask)>],
    work: &mut Vec<MuCarrierStep>,
    vals: &mut Vec<(CarrierMask, CarrierMask)>,
) {
    match arena.get(id) {
        None => vals.push((CarrierMask::EMPTY, CarrierMask::EMPTY)),
        Some(TypeNode::MuVar(idx)) => vals.push(resolve_var_carriers(*idx, depth, resolved_vars)),
        Some(TypeNode::Mu { body: inner, .. }) => {
            work.push(MuCarrierStep::Enter(*inner, depth.saturating_add(1)));
        }
        Some(TypeNode::Union(items)) => {
            work.push(MuCarrierStep::Union(items.len()));
            for &child in items.iter().rev() {
                work.push(MuCarrierStep::Enter(child, depth));
            }
        }
        Some(TypeNode::Inter(items)) => {
            work.push(MuCarrierStep::Inter(items.len()));
            for &child in items.iter().rev() {
                work.push(MuCarrierStep::Enter(child, depth));
            }
        }
        Some(TypeNode::Neg(inner)) => {
            work.push(MuCarrierStep::Neg);
            work.push(MuCarrierStep::Enter(*inner, depth));
        }
        Some(TypeNode::Diff(lhs, rhs)) => {
            work.push(MuCarrierStep::Diff);
            work.push(MuCarrierStep::Enter(*rhs, depth));
            work.push(MuCarrierStep::Enter(*lhs, depth));
        }
        Some(_) => vals.push((arena.carriers(id), arena.full_carriers(id))),
    }
}

/// Computes exact `(carriers, full_carriers)` along `body`'s top-level
/// unguarded Boolean/`Mu` spine, resolving free group variables `0..resolved_vars.len()`
/// from `resolved_vars` when non-empty.
pub(crate) fn compute_mu_carriers_with_vars(
    arena: &TypeArena,
    body: TypeId,
    resolved_vars: &[Option<(CarrierMask, CarrierMask)>],
) -> (CarrierMask, CarrierMask) {
    let mut work = vec![MuCarrierStep::Enter(body, 0)];
    let mut vals: Vec<(CarrierMask, CarrierMask)> = Vec::new();
    let mut memo: FastHashMap<(TypeId, u32), (CarrierMask, CarrierMask)> = FastHashMap::default();
    while let Some(step) = work.pop() {
        match step {
            MuCarrierStep::SaveMemo(id, depth) => {
                if let Some(&pair) = vals.last() {
                    memo.insert((id, depth), pair);
                }
            }
            MuCarrierStep::Enter(id, depth) => {
                if arena.mu_free_depth(id) == 0 {
                    vals.push((arena.carriers(id), arena.full_carriers(id)));
                    continue;
                }
                if let Some(&cached) = memo.get(&(id, depth)) {
                    vals.push(cached);
                    continue;
                }
                work.push(MuCarrierStep::SaveMemo(id, depth));
                enter_mu_carrier_node(arena, id, depth, resolved_vars, &mut work, &mut vals);
            }
            MuCarrierStep::Union(n) => fold_carrier_pair(&mut vals, n, true),
            MuCarrierStep::Inter(n) => fold_carrier_pair(&mut vals, n, false),
            MuCarrierStep::Neg => {
                let (vc, vf) = vals
                    .pop()
                    .unwrap_or((CarrierMask::EMPTY, CarrierMask::EMPTY));
                vals.push((CarrierMask::ALL.diff(vf), vc.complement()));
            }
            MuCarrierStep::Diff => {
                let (rc, rf) = vals
                    .pop()
                    .unwrap_or((CarrierMask::EMPTY, CarrierMask::EMPTY));
                let (lc, lf) = vals
                    .pop()
                    .unwrap_or((CarrierMask::EMPTY, CarrierMask::EMPTY));
                vals.push((lc.diff(rf), lf.diff(rc)));
            }
        }
    }
    vals.pop()
        .unwrap_or((CarrierMask::EMPTY, CarrierMask::EMPTY))
}

fn resolve_var_carriers(
    idx: u32,
    depth: u32,
    resolved_vars: &[Option<(CarrierMask, CarrierMask)>],
) -> (CarrierMask, CarrierMask) {
    if resolved_vars.is_empty() {
        let c = if idx <= depth {
            CarrierMask::EMPTY
        } else {
            CarrierMask::ALL
        };
        return (c, CarrierMask::EMPTY);
    }
    idx.checked_sub(depth)
        .and_then(|outer| resolved_vars.get(outer as usize).copied().flatten())
        .unwrap_or((CarrierMask::EMPTY, CarrierMask::EMPTY))
}

fn fold_carrier_pair(vals: &mut Vec<(CarrierMask, CarrierMask)>, n: usize, is_union: bool) {
    let start = vals.len().saturating_sub(n);
    let (mut c, mut f) = if is_union {
        (CarrierMask::EMPTY, CarrierMask::EMPTY)
    } else {
        (CarrierMask::ALL, CarrierMask::ALL)
    };
    for (vc, vf) in vals.drain(start..) {
        if is_union {
            c = c.union(vc);
            f = f.union(vf);
        } else {
            c = c.inter(vc);
            f = f.inter(vf);
        }
    }
    vals.push((c, f));
}

/// Returns `true` iff `MuVar(target)` occurs free inside `root` (iteratively).
pub(crate) fn has_free_mu_var(arena: &TypeArena, root: TypeId, target: u32) -> bool {
    let mut stack = vec![(root, target)];
    let mut visited: FastHashSet<(TypeId, u32)> = FastHashSet::default();
    while let Some((id, depth)) = stack.pop() {
        if arena.mu_free_depth(id) <= depth || !visited.insert((id, depth)) {
            continue;
        }
        let Some(node) = arena.get(id) else {
            continue;
        };
        match node {
            TypeNode::MuVar(idx) if *idx == depth => return true,
            TypeNode::Mu { body, .. } => stack.push((*body, depth.saturating_add(1))),
            _ => push_all_children(node, depth, &mut stack),
        }
    }
    false
}

pub(crate) fn push_all_children(node: &TypeNode, depth: u32, stack: &mut Vec<(TypeId, u32)>) {
    match node {
        TypeNode::AtomPayload { payload, .. }
        | TypeNode::Array { elem: payload, .. }
        | TypeNode::Set(payload)
        | TypeNode::Range { elem: payload, .. }
        | TypeNode::Neg(payload) => stack.push((*payload, depth)),
        TypeNode::Diff(lhs, rhs) => {
            stack.push((*lhs, depth));
            stack.push((*rhs, depth));
        }
        TypeNode::Tuple(items) | TypeNode::Union(items) | TypeNode::Inter(items) => {
            for &c in items.iter() {
                stack.push((c, depth));
            }
        }
        TypeNode::Record(rec) => {
            for f in &rec.fields {
                stack.push((f.ty, depth));
            }
        }
        TypeNode::Fn { params, ret } => {
            stack.push((*ret, depth));
            for &p in params.iter() {
                stack.push((p, depth));
            }
        }
        TypeNode::Morphism {
            guarantee,
            permission,
            val,
            ..
        } => {
            stack.push((*guarantee, depth));
            stack.push((*permission, depth));
            stack.push((*val, depth));
        }
        TypeNode::BiMap { key, val, .. } => {
            stack.push((*key, depth));
            stack.push((*val, depth));
        }
        _ => {}
    }
}

/// Populates cached 1-step unfoldings for closed contractive `Mu` nodes
/// iteratively without native recursion.
pub(crate) fn drain_pending_mu_unfoldings(
    arena: &mut TypeArena,
    pending: &mut Vec<TypeId>,
) -> Result<(), TypeRefusal> {
    while let Some(mu_id) = pending.pop() {
        if arena.mu_unfolded.contains_key(&mu_id) {
            continue;
        }
        let Some(&TypeNode::Mu { body, .. }) = arena.get(mu_id) else {
            continue;
        };
        if arena.mu_free_depth(mu_id) != 0 || !is_contractive_mu(arena, body) {
            continue;
        }
        let unfolded = rewrite_mu_vars(
            arena,
            body,
            VarRewrite::Unfold {
                target: 0,
                replacement: mu_id,
            },
            pending,
        )?;
        arena.mu_unfolded.insert(mu_id, unfolded);
    }
    Ok(())
}

/// Performs one-step unfolding of a `TypeNode::Mu` (`mu X. body -> body[0 := mu X. body]`).
/// Non-`Mu` types are returned unchanged.
pub fn unfold_mu(arena: &mut TypeArena, id: TypeId) -> Result<TypeId, TypeRefusal> {
    if let Some(cached) = arena.unfolded_mu(id) {
        return Ok(cached);
    }
    let Some(&TypeNode::Mu { body, .. }) = arena.get(id) else {
        return Ok(id);
    };
    substitute_mu_var(arena, body, 0, id)
}

/// Unfolds all outermost `TypeNode::Mu` wrappers iteratively until a guarded
/// head node is reached.
pub fn unfold_head(arena: &mut TypeArena, mut id: TypeId) -> Result<TypeId, TypeRefusal> {
    let mut seen = FastHashSet::default();
    while matches!(arena.get(id), Some(TypeNode::Mu { .. })) {
        if !seen.insert(id) {
            return Err(TypeRefusal::recursive_budget_exceeded(
                "non-contractive head unfolding cycle",
            ));
        }
        id = unfold_mu(arena, id)?;
    }
    Ok(id)
}

impl TypeArena {
    pub(crate) fn mu_meta_of(&self, id: TypeId) -> MuMeta {
        self.mu_meta
            .get(id.index())
            .copied()
            .unwrap_or(MuMeta::CLOSED)
    }

    /// Returns the strict upper bound on free de Bruijn `MuVar` indices in `id` (`0` iff closed).
    #[must_use]
    pub fn mu_free_depth(&self, id: TypeId) -> u32 {
        self.mu_meta_of(id).free_depth
    }

    /// Returns `true` iff `id` is or transitively contains a [`TypeNode::Mu`].
    #[must_use]
    pub fn contains_mu(&self, id: TypeId) -> bool {
        self.mu_meta_of(id).contains_mu
    }

    /// Returns `true` iff `id` contains an unbound `MuVar` or an un-unfolded/non-contractive raw `Mu`.
    #[must_use]
    pub(crate) fn has_invalid_mu(&self, id: TypeId) -> bool {
        let m = self.mu_meta_of(id);
        m.free_depth > 0
            || m.has_raw_mu
            || (matches!(self.get(id), Some(TypeNode::Mu { .. })) && self.unfolded_mu(id).is_none())
    }

    /// Returns the precomputed 1-step unfolding of a closed contractive `Mu` node in `O(1)`.
    #[must_use]
    pub fn unfolded_mu(&self, id: TypeId) -> Option<TypeId> {
        self.mu_unfolded.get(&id).copied()
    }

    /// Returns `(group_id, member_index)` iff `id` is a member of a mutually recursive `mu_group`.
    #[must_use]
    pub fn mu_group_member(&self, id: TypeId) -> Option<(u32, u32)> {
        self.mu_member_of.get(&id).copied()
    }

    /// Returns the number of members in mutually recursive group `group_id`.
    #[must_use]
    pub fn mu_group_len(&self, group_id: u32) -> Option<usize> {
        self.mu_groups
            .get(group_id as usize)
            .map(|g| g.members.len())
    }

    pub(crate) fn mu_group_data(&self, group_id: u32) -> Option<&MuGroupData> {
        self.mu_groups.get(group_id as usize)
    }

    pub(crate) fn alloc_mu_group_member(
        &mut self,
        name: Option<SymId>,
        scc_summary: TypeId,
        carriers: CarrierMask,
        full: CarrierMask,
    ) -> Result<TypeId, TypeRefusal> {
        if self.nodes.len() >= self.max_nodes {
            self.overflowed = true;
            return Err(TypeRefusal::capacity_overflow("type arena"));
        }
        let id = self.nodes.try_push(TypeNode::Mu {
            name,
            body: scc_summary,
        })?;
        self.carriers.push(carriers);
        self.full_carriers.push(full);
        self.mu_meta.push(MuMeta {
            free_depth: 0,
            contains_mu: true,
            has_raw_mu: false,
        });
        Ok(id)
    }

    /// Interns a bound de Bruijn recursive type variable `MuVar(index)` (`0` = innermost `Mu`).
    pub fn mu_var(&mut self, index: u32) -> TypeId {
        self.intern_raw(TypeNode::MuVar(index))
    }

    /// Validates and interns a contractive, monotone-in-emptiness recursive type
    /// `mu name. body` (`design/04-01 §2.3`).
    ///
    /// Eliminates dead binders automatically when `MuVar(0)` does not occur free
    /// in `body` (shifting outer free variables down by 1).
    pub fn mu(&mut self, name: Option<SymId>, body: TypeId) -> Result<TypeId, MuError> {
        self.check_capacity()?;
        validate_mu(self, body)?;
        if !has_free_mu_var(self, body, 0) {
            return Ok(shift_mu_vars(self, body, -1, 1)?);
        }
        Ok(self.try_intern_raw(TypeNode::Mu { name, body })?)
    }

    /// Validates and lowers a finite mutually recursive system of `k` equations
    /// into `k` closed contractive `TypeId`s via Tarjan SCC decomposition and
    /// compact `O(|G|)` graph-backed SCC lowering (`MuVar(i)` refers to `defs[i]`).
    pub fn mu_group(&mut self, defs: &[(Option<SymId>, TypeId)]) -> Result<Vec<TypeId>, MuError> {
        self.check_capacity()?;
        validate_mu_group(self, defs)?;
        lower_mu_group(self, defs)
    }

    /// One-step unfolding of `id` (`mu X. body -> body[0 := mu X. body]`).
    pub fn unfold_mu(&mut self, id: TypeId) -> Result<TypeId, TypeRefusal> {
        unfold_mu(self, id)
    }
}
