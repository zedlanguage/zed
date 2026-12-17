//! Strictly iterative Finite Subterm Instantiation Checker enforcing Rule 3 of
//! `design/04-06 §8.3` for monomorphic introspective generics (`T::shape`/`T::fields`).
//!
//! Safely traverses cyclic [`TypeNode::Mu`] and mutually recursive `Mu` groups
//! with visited-set deduplication under explicit [`StageLimits`].

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::Span;
use zed_types::{TypeArena, TypeId, TypeNode, format_type, unfold_head};

use crate::bta::BtaError;
use crate::{StageError, StageLimits};

/// Request to verify Rule 3 of `design/04-06 §8.3` (Finite Subterm Instantiation)
/// for one introspective generic instantiation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubtermCheckRequest<'a> {
    /// Human-readable introspective generic function name.
    pub func_name: &'a str,
    /// Root concrete type `T` at which the generic is instantiated.
    pub root_ty: TypeId,
    /// Recursive introspective calls `(recursive_arg_ty, call_span)` inside the instance.
    pub recursive_calls: &'a [(TypeId, Span)],
}

/// Record of one rejected growing recursive instantiation with diagnostic witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubtermViolation {
    /// Root type `T`.
    pub root_ty: TypeId,
    /// Offending non-subterm recursive type argument.
    pub offending_ty: TypeId,
    /// Call-site span.
    pub call_span: Span,
    /// Structured diagnostic carrying `E_INTROSPECT_NON_SUBTERM_REC`.
    pub diag: DiagDoc,
}

/// Outcome of a successful Finite Subterm Instantiation check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubtermCheckReport {
    /// Root instantiated type `T`.
    pub root_ty: TypeId,
    /// Total distinct types reachable in the regular unfolding of `root_ty`.
    pub regular_subterm_count: usize,
    /// Number of recursive calls verified within `regular_subterms(root_ty)`.
    pub checked_calls: usize,
    /// Work units consumed during traversal.
    pub work_used: u64,
}

/// Strictly iterative `O(|subterms|)` collection of every [`TypeId`] reachable
/// in the regular unfolding of `root_ty` (including `root_ty` itself), safely
/// handling cyclic [`TypeNode::Mu`] types and enforcing `work_limit`.
pub fn collect_regular_subterms_iterative(
    arena: &mut TypeArena,
    root_ty: TypeId,
    work_limit: u64,
) -> Result<(FastHashSet<TypeId>, u64), BtaError> {
    let mut visited: FastHashSet<TypeId> = FastHashSet::default();
    let mut worklist: Vec<TypeId> = vec![root_ty];
    let mut work = 0u64;
    while let Some(cur) = worklist.pop() {
        if !visited.insert(cur) {
            continue;
        }
        work = work.saturating_add(1);
        if work > work_limit {
            return Err(StageError::WorkLimitExceeded { limit: work_limit }.into());
        }
        let Some(node) = arena.get(cur).cloned() else {
            continue;
        };
        if let TypeNode::Mu { body, .. } = node {
            let next = match arena.unfolded_mu(cur) {
                Some(unfolded) => unfolded,
                None => unfold_head(arena, cur).unwrap_or(body),
            };
            worklist.push(next);
        } else {
            push_type_children(&node, &mut worklist);
        }
    }
    Ok((visited, work))
}

/// Read-only strictly iterative `O(|subterms|)` regular-subterm collector over
/// an immutable [`TypeArena`] (reusing precomputed `O(1)` `Mu` unfoldings).
pub fn collect_regular_subterms_readonly(
    arena: &TypeArena,
    root_ty: TypeId,
    work_limit: u64,
) -> Result<(FastHashSet<TypeId>, u64), BtaError> {
    let mut visited: FastHashSet<TypeId> = FastHashSet::default();
    let mut worklist: Vec<TypeId> = vec![root_ty];
    let mut work = 0u64;
    while let Some(cur) = worklist.pop() {
        if !visited.insert(cur) {
            continue;
        }
        work = work.saturating_add(1);
        if work > work_limit {
            return Err(StageError::WorkLimitExceeded { limit: work_limit }.into());
        }
        let Some(node) = arena.get(cur) else {
            continue;
        };
        if let TypeNode::Mu { body, .. } = *node {
            worklist.push(arena.unfolded_mu(cur).unwrap_or(body));
        } else {
            push_type_children(node, &mut worklist);
        }
    }
    Ok((visited, work))
}

fn push_type_children(node: &TypeNode, out: &mut Vec<TypeId>) {
    match node {
        TypeNode::AtomPayload { payload, .. } => out.push(*payload),
        TypeNode::Tuple(items) | TypeNode::Union(items) | TypeNode::Inter(items) => {
            out.extend(items.iter().copied());
        }
        TypeNode::Record(rec) => out.extend(rec.fields.iter().map(|f| f.ty)),
        TypeNode::Neg(inner)
        | TypeNode::Array { elem: inner, .. }
        | TypeNode::Set(inner)
        | TypeNode::Range { elem: inner, .. } => out.push(*inner),
        TypeNode::Diff(lhs, rhs)
        | TypeNode::BiMap {
            key: lhs, val: rhs, ..
        } => {
            out.push(*lhs);
            out.push(*rhs);
        }
        TypeNode::Morphism {
            guarantee,
            permission,
            val,
            ..
        } => {
            out.push(*guarantee);
            out.push(*permission);
            out.push(*val);
        }
        TypeNode::Fn { params, ret } => {
            out.extend(params.iter().copied());
            out.push(*ret);
        }
        TypeNode::Never
        | TypeNode::Any
        | TypeNode::Unit
        | TypeNode::Bool
        | TypeNode::BoolLit(_)
        | TypeNode::Int(_)
        | TypeNode::Rat
        | TypeNode::Float(_)
        | TypeNode::Utf8String
        | TypeNode::Bytes
        | TypeNode::AnyAtom
        | TypeNode::Atom(_)
        | TypeNode::MuVar(_)
        | TypeNode::Mu { .. } => {}
    }
}

/// Verifies Rule 3 of `design/04-06 §8.3`: every recursive introspective call
/// in `req` MUST instantiate at `req.root_ty` or a type strictly reachable in
/// the regular unfolding of `req.root_ty`.
pub fn check_finite_subterm_instantiations(
    arena: &mut TypeArena,
    interner: &Interner,
    req: &SubtermCheckRequest<'_>,
    limits: StageLimits,
) -> Result<SubtermCheckReport, BtaError> {
    let (allowed, mut work) =
        collect_regular_subterms_iterative(arena, req.root_ty, limits.work_limit)?;
    for &(rec_ty, call_span) in req.recursive_calls {
        work = work.saturating_add(1);
        if work > limits.work_limit {
            return Err(StageError::WorkLimitExceeded {
                limit: limits.work_limit,
            }
            .into());
        }
        if !allowed.contains(&rec_ty) {
            return Err(BtaError::NonSubtermRecursiveInstantiation {
                func_name: req.func_name.to_owned(),
                root_ty: req.root_ty,
                offending_ty: rec_ty,
                root_display: format_type(arena, interner, req.root_ty),
                offending_display: format_type(arena, interner, rec_ty),
                call_span,
            });
        }
    }
    Ok(SubtermCheckReport {
        root_ty: req.root_ty,
        regular_subterm_count: allowed.len(),
        checked_calls: req.recursive_calls.len(),
        work_used: work,
    })
}

/// Verifies finite subterm instantiation across a mutually recursive cluster
/// of introspective generics: every edge `(caller, callee, arg_ty, span)`
/// reachable from `(entry_def, entry_ty)` MUST pass a type in
/// `regular_subterms(entry_ty)`.
pub fn check_introspective_scc_subterms(
    arena: &mut TypeArena,
    interner: &Interner,
    entry_def: DefId,
    entry_name: &str,
    entry_ty: TypeId,
    edges: &[(DefId, DefId, TypeId, Span)],
    limits: StageLimits,
) -> Result<SubtermCheckReport, BtaError> {
    let (allowed, mut work) =
        collect_regular_subterms_iterative(arena, entry_ty, limits.work_limit)?;
    let mut adj: FastHashMap<DefId, Vec<(DefId, TypeId, Span)>> = FastHashMap::default();
    for &(src, dst, arg_ty, span) in edges {
        adj.entry(src).or_default().push((dst, arg_ty, span));
    }
    let mut visited_defs: FastHashSet<DefId> = FastHashSet::default();
    let mut stack = vec![entry_def];
    let mut checked_calls = 0usize;
    while let Some(cur) = stack.pop() {
        if !visited_defs.insert(cur) {
            continue;
        }
        let Some(outs) = adj.get(&cur) else {
            continue;
        };
        for &(dst, arg_ty, call_span) in outs {
            work = work.saturating_add(1);
            if work > limits.work_limit {
                return Err(StageError::WorkLimitExceeded {
                    limit: limits.work_limit,
                }
                .into());
            }
            checked_calls += 1;
            if !allowed.contains(&arg_ty) {
                return Err(BtaError::NonSubtermRecursiveInstantiation {
                    func_name: entry_name.to_owned(),
                    root_ty: entry_ty,
                    offending_ty: arg_ty,
                    root_display: format_type(arena, interner, entry_ty),
                    offending_display: format_type(arena, interner, arg_ty),
                    call_span,
                });
            }
            stack.push(dst);
        }
    }
    Ok(SubtermCheckReport {
        root_ty: entry_ty,
        regular_subterm_count: allowed.len(),
        checked_calls,
        work_used: work,
    })
}

impl SubtermViolation {
    /// Converts a [`BtaError::NonSubtermRecursiveInstantiation`] into a structured
    /// `zed-diag` [`DiagDoc`] carrying `E_INTROSPECT_NON_SUBTERM_REC`.
    #[must_use]
    pub fn from_error(err: &BtaError) -> Option<Self> {
        let BtaError::NonSubtermRecursiveInstantiation {
            func_name,
            root_ty,
            offending_ty,
            root_display,
            offending_display,
            call_span,
        } = err
        else {
            return None;
        };
        let diag = DiagDoc::error(
            zed_check::introspect::E_INTROSPECT_NON_SUBTERM_REC,
            *call_span,
            format!(
                "introspective generic `{func_name}` instantiated recursively at non-subterm `{offending_display}` while checking `{root_display}`"
            ),
        )
        .with_note(
            "recursive introspective calls may only pass `T` or a type strictly reachable in the regular unfolding of `T`",
        );
        Some(Self {
            root_ty: *root_ty,
            offending_ty: *offending_ty,
            call_span: *call_span,
            diag,
        })
    }
}
