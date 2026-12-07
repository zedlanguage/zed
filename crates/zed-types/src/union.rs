//! Set-theoretic pattern acceptance, union narrowing, narrowed component
//! projection, and incremental `match` coverage tracking (`R2-02` `union-narrow`).
//!
//! All traversals are strictly iterative (`Vec` worklists, zero native
//! recursion) and avoid exponential `2^k` or-pattern expansion by building
//! pattern acceptance/coverage types in one linear `O(|pat|)` pass.

use zed_intern::SymId;
use zed_num::Rat;

use crate::arena::{TypeArena, TypeId, TypeNode};
use crate::dnf_atom::PayloadExpr;
use crate::empty::EmptyEngine;
use crate::error::TypeRefusal;

pub use crate::union_project::{project_atom_payload, project_record_field, project_tuple_elem};
pub use crate::union_tracker::{ArmCheckOutcome, ArmResidueSnapshot, MatchTracker};

/// Compact `Copy` handle for a syntax-independent pattern node inside [`PatArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PatIdx(pub u32);

/// Syntax-independent pattern representation used for set-theoretic acceptance,
/// coverage subtraction, and Maranget single-or-expansion queries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PatNode {
    /// Wildcard `_` or variable binder `x` (accepts and covers `any`).
    Wild,
    /// Exact semantic type pattern (`is T`, scalar literal, or integer range).
    Exact(TypeId),
    /// Concrete string literal pattern (accepts `Utf8String`, type-level cover is `never`).
    StrLit(SymId),
    /// Concrete rational literal pattern (accepts `rat`, type-level cover is `never`).
    RatLit(Rat),
    /// Bare atom `#tag` or payload atom `#tag(payload)`.
    Atom {
        /// Interned atom tag.
        name: SymId,
        /// Optional payload sub-pattern.
        payload: Option<PatIdx>,
    },
    /// Fixed-arity tuple pattern `(p0, ..., pk-1)`.
    Tuple(Vec<PatIdx>),
    /// Open structural record or struct pattern `{ f1: p1, ... }`.
    Record {
        /// Optional enclosing struct record type (`Some` for `Point(...)`, `None` for `{ ... }`).
        struct_ty: Option<TypeId>,
        /// Written field sub-patterns.
        fields: Vec<(SymId, PatIdx)>,
    },
    /// Disjunction `(p1 | ... | pn)`.
    Or(Vec<PatIdx>),
    /// Non-exact/opaque pattern accepting `accept_ty` while covering `never`.
    Opaque(TypeId),
}

/// Flat arena storing [`PatNode`]s referenced by `Copy` [`PatIdx`] handles.
#[derive(Clone, Debug, Default)]
pub struct PatArena {
    nodes: Vec<PatNode>,
}

impl PatArena {
    /// Creates an empty pattern arena.
    #[must_use]
    pub const fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    /// Allocates `node` and returns its [`PatIdx`] handle.
    pub fn alloc(&mut self, node: PatNode) -> PatIdx {
        let idx = u32::try_from(self.nodes.len()).unwrap_or(u32::MAX);
        self.nodes.push(node);
        PatIdx(idx)
    }

    /// Looks up a pattern node by handle.
    #[must_use]
    pub fn get(&self, idx: PatIdx) -> Option<&PatNode> {
        self.nodes.get(idx.0 as usize)
    }

    /// Computes both `(accept_ty, cover_ty)` for `root` in linear `O(|pat|)` time
    /// without expanding nested `Or` nodes.
    #[must_use]
    pub fn pat_types(&self, arena: &mut TypeArena, root: PatIdx) -> (TypeId, TypeId) {
        let (accept, has_non_exact) = eval_pat_type(self, arena, root, EvalMode::Accept);
        if !has_non_exact {
            return (accept, accept);
        }
        let (cover, _) = eval_pat_type(self, arena, root, EvalMode::Cover);
        (accept, cover)
    }

    /// Computes `⟦root[target := replacement]⟧` in one linear `O(|pat|)` pass
    /// for Maranget single-or-expansion (`L2.7b`).
    #[must_use]
    pub fn pat_accept_with_override(
        &self,
        arena: &mut TypeArena,
        root: PatIdx,
        target: PatIdx,
        replacement: TypeId,
    ) -> TypeId {
        eval_pat_type(
            self,
            arena,
            root,
            EvalMode::Override {
                target,
                replacement,
            },
        )
        .0
    }
}

#[derive(Clone, Copy)]
enum EvalMode {
    Accept,
    Cover,
    Override { target: PatIdx, replacement: TypeId },
}

enum PatEvalStep {
    Enter(PatIdx),
    FinishAtom(SymId),
    FinishTuple(usize),
    FinishRecord {
        struct_ty: Option<TypeId>,
        names: Vec<SymId>,
    },
    FinishOr(usize),
}

fn eval_pat_type(
    pats: &PatArena,
    arena: &mut TypeArena,
    root: PatIdx,
    mode: EvalMode,
) -> (TypeId, bool) {
    let mut work = vec![PatEvalStep::Enter(root)];
    let mut out: Vec<TypeId> = Vec::new();
    let mut has_non_exact = false;
    while let Some(step) = work.pop() {
        match step {
            PatEvalStep::Enter(idx) => {
                if let EvalMode::Override {
                    target,
                    replacement,
                } = mode
                    && idx == target
                {
                    out.push(replacement);
                    continue;
                }
                enter_pat_node(
                    pats,
                    arena,
                    idx,
                    mode,
                    &mut has_non_exact,
                    &mut work,
                    &mut out,
                );
            }
            PatEvalStep::FinishAtom(tag) => {
                let pay = out.pop().unwrap_or(arena.never);
                out.push(arena.atom_payload(tag, pay));
            }
            PatEvalStep::FinishTuple(n) => {
                let start = out.len().saturating_sub(n);
                let elems: Vec<TypeId> = out.drain(start..).collect();
                out.push(arena.tuple(elems));
            }
            PatEvalStep::FinishRecord { struct_ty, names } => {
                let start = out.len().saturating_sub(names.len());
                let field_tys: Vec<TypeId> = out.drain(start..).collect();
                let rec = arena.record(names.into_iter().zip(field_tys));
                let merged = match struct_ty {
                    Some(st) => arena.inter([st, rec]),
                    None => rec,
                };
                out.push(merged);
            }
            PatEvalStep::FinishOr(n) => {
                let start = out.len().saturating_sub(n);
                let alts: Vec<TypeId> = out.drain(start..).collect();
                out.push(arena.union(alts));
            }
        }
    }
    (out.pop().unwrap_or(arena.never), has_non_exact)
}

fn enter_pat_node(
    pats: &PatArena,
    arena: &mut TypeArena,
    idx: PatIdx,
    mode: EvalMode,
    has_non_exact: &mut bool,
    work: &mut Vec<PatEvalStep>,
    out: &mut Vec<TypeId>,
) {
    let is_cover = matches!(mode, EvalMode::Cover);
    let override_target = match mode {
        EvalMode::Override { target, .. } => Some(target),
        _ => None,
    };
    let Some(node) = pats.get(idx) else {
        out.push(arena.never);
        return;
    };
    match node {
        PatNode::Wild => out.push(arena.any),
        PatNode::Exact(ty) => out.push(*ty),
        PatNode::StrLit(_) => {
            *has_non_exact = true;
            out.push(if is_cover { arena.never } else { arena.str_ty });
        }
        PatNode::RatLit(_) => {
            *has_non_exact = true;
            out.push(if is_cover { arena.never } else { arena.rat_ty });
        }
        PatNode::Opaque(ty) => {
            *has_non_exact = true;
            out.push(if is_cover { arena.never } else { *ty });
        }
        PatNode::Atom {
            name,
            payload: None,
        } => out.push(arena.atom(*name)),
        PatNode::Atom {
            name,
            payload: Some(sub),
        } => {
            work.push(PatEvalStep::FinishAtom(*name));
            work.push(PatEvalStep::Enter(*sub));
        }
        PatNode::Tuple(items) if items.is_empty() => out.push(arena.unit),
        PatNode::Tuple(items) => {
            work.push(PatEvalStep::FinishTuple(items.len()));
            for &sub in items.iter().rev() {
                work.push(PatEvalStep::Enter(sub));
            }
        }
        PatNode::Record { struct_ty, fields } => {
            if fields.is_empty() {
                out.push(struct_ty.unwrap_or(arena.any_struct));
            } else {
                let names: Vec<SymId> = fields.iter().map(|(n, _)| *n).collect();
                work.push(PatEvalStep::FinishRecord {
                    struct_ty: *struct_ty,
                    names,
                });
                for &(_, sub) in fields.iter().rev() {
                    work.push(PatEvalStep::Enter(sub));
                }
            }
        }
        PatNode::Or(alts) => push_flat_or(pats, alts, override_target, work),
    }
}

fn push_flat_or(
    pats: &PatArena,
    alts: &[PatIdx],
    override_target: Option<PatIdx>,
    work: &mut Vec<PatEvalStep>,
) {
    let mut flat = Vec::with_capacity(alts.len());
    let mut stack: Vec<PatIdx> = alts.iter().copied().rev().collect();
    while let Some(sub) = stack.pop() {
        if Some(sub) != override_target
            && let Some(PatNode::Or(nested)) = pats.get(sub)
        {
            for &n in nested.iter().rev() {
                stack.push(n);
            }
        } else {
            flat.push(sub);
        }
    }
    work.push(PatEvalStep::FinishOr(flat.len()));
    for alt in flat.into_iter().rev() {
        work.push(PatEvalStep::Enter(alt));
    }
}

/// Narrows `scrutinee` against `pat_ty` by distributing over union branches,
/// intersecting tuples/records/atoms structurally, and dropping empty branches.
pub fn narrow_union_type(
    arena: &mut TypeArena,
    scrutinee: TypeId,
    pat_ty: TypeId,
) -> Result<TypeId, TypeRefusal> {
    if scrutinee == arena.never || pat_ty == arena.never {
        return Ok(arena.never);
    }
    if pat_ty == arena.any {
        return Ok(scrutinee);
    }
    if scrutinee == arena.any {
        return Ok(pat_ty);
    }
    if !arena.carriers(scrutinee).intersects(arena.carriers(pat_ty)) {
        return Ok(arena.never);
    }
    let scrut_arms = split_union_arms(arena, scrutinee);
    let pat_arms = split_union_arms(arena, pat_ty);
    let buckets =
        (pat_arms.len() > 1).then(|| crate::union_project::ArmBuckets::build(arena, &pat_arms));
    let mut candidates = Vec::new();
    for &sa in &scrut_arms {
        if !arena.carriers(sa).intersects(arena.carriers(pat_ty)) {
            continue;
        }
        if let Some(ref b) = buckets {
            let mut pairs = Vec::new();
            b.visit_matching(arena, sa, |pa| {
                if arena.carriers(sa).intersects(arena.carriers(pa)) {
                    pairs.push(pa);
                }
            });
            for pa in pairs {
                let inter = intersect_branch_structural(arena, sa, pa);
                if inter != arena.never {
                    candidates.push(inter);
                }
            }
        } else {
            let inter = intersect_branch_structural(arena, sa, pat_ty);
            if inter != arena.never {
                candidates.push(inter);
            }
        }
    }
    if candidates.is_empty() {
        return Ok(arena.never);
    }
    let mut engine = EmptyEngine::new(arena);
    let mut surviving = Vec::with_capacity(candidates.len());
    for cand in candidates {
        if !engine.is_empty(cand)? {
            surviving.push(cand);
        }
    }
    Ok(arena.union(surviving))
}

fn split_union_arms(arena: &TypeArena, ty: TypeId) -> Vec<TypeId> {
    let mut out = Vec::new();
    let mut stack = vec![ty];
    let mut seen_mu = zed_hash::FastHashSet::default();
    while let Some(id) = stack.pop() {
        match arena.get(id) {
            Some(TypeNode::Union(items)) => {
                for &item in items.iter().rev() {
                    stack.push(item);
                }
            }
            Some(TypeNode::Mu { .. }) => {
                if seen_mu.insert(id)
                    && let Some(unfolded) = arena.unfolded_mu(id)
                {
                    stack.push(unfolded);
                } else {
                    out.push(id);
                }
            }
            _ => out.push(id),
        }
    }
    out
}

/// Intersects `lhs` and `rhs`, structurally distributing tuple component
/// intersections and pushing `Diff(lhs, neg)` cleanly.
pub(crate) fn intersect_branch_structural(
    arena: &mut TypeArena,
    lhs: TypeId,
    rhs: TypeId,
) -> TypeId {
    enum Step {
        Enter(TypeId, TypeId),
        FinishTuple(usize),
        FinishDiff(TypeId),
    }
    let mut work = vec![Step::Enter(lhs, rhs)];
    let mut out: Vec<TypeId> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Enter(a, b) => {
                if a == arena.never || b == arena.never {
                    out.push(arena.never);
                } else if a == arena.any {
                    out.push(b);
                } else if b == arena.any || a == b {
                    out.push(a);
                } else if !arena.carriers(a).intersects(arena.carriers(b)) {
                    out.push(arena.never);
                } else if let Some(TypeNode::Diff(inner, neg)) = arena.get(a).cloned() {
                    work.push(Step::FinishDiff(neg));
                    work.push(Step::Enter(inner, b));
                } else if let (Some(TypeNode::Tuple(ta)), Some(TypeNode::Tuple(tb))) =
                    (arena.get(a).cloned(), arena.get(b).cloned())
                {
                    if ta.len() != tb.len() {
                        out.push(arena.never);
                    } else {
                        work.push(Step::FinishTuple(ta.len()));
                        for (&ea, &eb) in ta.iter().zip(tb.iter()).rev() {
                            work.push(Step::Enter(ea, eb));
                        }
                    }
                } else {
                    out.push(arena.inter([a, b]));
                }
            }
            Step::FinishTuple(n) => {
                let start = out.len().saturating_sub(n);
                let elems: Vec<TypeId> = out.drain(start..).collect();
                out.push(arena.tuple(elems));
            }
            Step::FinishDiff(neg) => {
                let base = out.pop().unwrap_or(arena.never);
                out.push(arena.diff(base, neg));
            }
        }
    }
    out.pop().unwrap_or(arena.never)
}

/// Iteratively materializes a [`PayloadExpr`] back into a canonical [`TypeId`].
pub(crate) fn payload_expr_to_ty(arena: &mut TypeArena, expr: &PayloadExpr) -> TypeId {
    enum Step<'a> {
        Enter(&'a PayloadExpr),
        Not,
        Or(usize),
        And(usize),
    }
    let mut work = vec![Step::Enter(expr)];
    let mut vals = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Step::Enter(PayloadExpr::Empty) => vals.push(arena.never),
            Step::Enter(PayloadExpr::Any) => vals.push(arena.any),
            Step::Enter(PayloadExpr::Pos(t)) => vals.push(*t),
            Step::Enter(PayloadExpr::Not(inner)) => {
                work.push(Step::Not);
                work.push(Step::Enter(inner));
            }
            Step::Enter(PayloadExpr::Or(items)) => {
                work.push(Step::Or(items.len()));
                for it in items.iter().rev() {
                    work.push(Step::Enter(it));
                }
            }
            Step::Enter(PayloadExpr::And(items)) => {
                work.push(Step::And(items.len()));
                for it in items.iter().rev() {
                    work.push(Step::Enter(it));
                }
            }
            Step::Not => {
                let v = vals.pop().unwrap_or(arena.never);
                vals.push(arena.neg(v));
            }
            Step::Or(n) => {
                let s = vals.len().saturating_sub(n);
                let items: Vec<TypeId> = vals.drain(s..).collect();
                vals.push(arena.union(items));
            }
            Step::And(n) => {
                let s = vals.len().saturating_sub(n);
                let items: Vec<TypeId> = vals.drain(s..).collect();
                vals.push(arena.inter(items));
            }
        }
    }
    vals.pop().unwrap_or(arena.never)
}
