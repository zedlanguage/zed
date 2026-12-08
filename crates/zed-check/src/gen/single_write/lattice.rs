//! Three-point path-sensitive write-count lattice (`Unwritten < WrittenOnce < Conflict`)
//! and AST/dead-branch helper predicates for [`super`] (`design/03-05b §3.2`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId, StmtId, is_primed_name, primed_base_name};
use zed_types::TypeNode;

use crate::env::TypeEnv;

/// Static control-flow cause explaining how two reachable writes to `x'` collided.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ConflictCause {
    /// Two writes executed sequentially along the same path (including duplicate
    /// targets in a single multi-target binding).
    Sequential,
    /// A write inside a branch arm fell through into a subsequent write.
    BranchThenAfter,
    /// A write nested inside the right-hand side of `x' = ...` collided with the
    /// enclosing next-state assignment.
    NestedExprAndStmt,
    /// An outer loop state variable was written inside an inner loop or non-injective
    /// `for` whose maximum trip count exceeds `1` (or is unbounded).
    InnerLoopMultiTrip(Span),
}

/// Finite three-point lattice element (`Unwritten < WrittenOnce < Conflict`).
///
/// `Unwritten` is represented sparsely by absence in [`WriteMap`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum WriteState {
    /// Variable has been assigned at most once on every reaching path so far.
    WrittenOnce {
        /// Span of the first reachable assignment witness.
        first: Span,
        /// Optional enclosing statement handle for verified repair construction.
        first_stmt: Option<StmtId>,
        /// `true` iff this write state merged across a branch join (`if`/`match`/`else`/`&&`/`||`).
        via_branch: bool,
        /// Span of a one-armed braced `if` when this state came from its `then` arm.
        branch_if_span: Option<Span>,
    },
    /// Variable has already collided on a reachable path (suppresses duplicate spam).
    Conflict {
        /// Span of the earlier reachable write witness.
        first: Span,
        /// Span of the colliding later write witness.
        second: Span,
        /// Exact path cause recorded on first collision.
        cause: ConflictCause,
    },
}

/// Sparse abstract write state mapping each written canonical variable symbol to its
/// [`WriteState`]; omitted keys denote `Unwritten`.
pub(super) type WriteMap = FastHashMap<SymId, WriteState>;

/// Pure state transition `sigma[x] + WrittenOnce` for [`super::env::WriteEnv`].
pub(super) fn next_write_state(
    prev: Option<WriteState>,
    var: SymId,
    span: Span,
    stmt: Option<StmtId>,
    cause_if_conflict: ConflictCause,
) -> Option<(WriteState, Option<ConflictWitness>)> {
    match prev {
        None => Some((
            WriteState::WrittenOnce {
                first: span,
                first_stmt: stmt,
                via_branch: false,
                branch_if_span: None,
            },
            None,
        )),
        Some(WriteState::WrittenOnce {
            first,
            first_stmt,
            via_branch,
            branch_if_span,
        }) => {
            let cause = match cause_if_conflict {
                ConflictCause::NestedExprAndStmt | ConflictCause::InnerLoopMultiTrip(_) => {
                    cause_if_conflict
                }
                _ if via_branch => ConflictCause::BranchThenAfter,
                other => other,
            };
            Some((
                WriteState::Conflict {
                    first,
                    second: span,
                    cause,
                },
                Some(ConflictWitness {
                    var,
                    first,
                    second: span,
                    first_stmt,
                    second_stmt: stmt,
                    branch_if_span: (cause == ConflictCause::BranchThenAfter)
                        .then_some(branch_if_span)
                        .flatten(),
                    cause,
                }),
            ))
        }
        Some(WriteState::Conflict { .. }) => None,
    }
}

/// Diagnostic witness emitted when a variable transitions from `WrittenOnce` to `Conflict`
/// (or hits a multi-trip inner loop).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ConflictWitness {
    /// Canonical loop variable symbol (base `x`, or primed `x'` if uninterned).
    pub(super) var: SymId,
    /// Earlier write span (same as `second` when triggered solely by a multi-trip inner loop).
    pub(super) first: Span,
    /// Colliding write span.
    pub(super) second: Span,
    /// Optional statement handle for `first` (used for verified repairs).
    pub(super) first_stmt: Option<StmtId>,
    /// Optional statement handle for `second` (used for verified repairs).
    pub(super) second_stmt: Option<StmtId>,
    /// Enclosing one-armed `if` span when `cause` is [`ConflictCause::BranchThenAfter`]
    /// from a one-armed braced conditional.
    pub(super) branch_if_span: Option<Span>,
    /// Path cause witness.
    pub(super) cause: ConflictCause,
}

/// Pointwise maximum of a present [`WriteState`] and an optional sibling
/// [`WriteState`] across mutually exclusive arms, marking `via_branch: true`
/// whenever the arms differ or a write occurred inside a branch.
#[must_use]
pub(super) fn join_two_states(
    left: WriteState,
    right: Option<WriteState>,
    one_armed_if: Option<Span>,
) -> WriteState {
    match (left, right) {
        (c @ WriteState::Conflict { .. }, _) | (_, Some(c @ WriteState::Conflict { .. })) => c,
        (
            WriteState::WrittenOnce {
                first,
                first_stmt,
                branch_if_span,
                ..
            },
            None,
        ) => WriteState::WrittenOnce {
            first,
            first_stmt,
            via_branch: true,
            branch_if_span: one_armed_if.or(branch_if_span),
        },
        (
            WriteState::WrittenOnce {
                first: f1,
                first_stmt: s1,
                via_branch: vb1,
                branch_if_span: bi1,
            },
            Some(WriteState::WrittenOnce {
                first: f2,
                via_branch: vb2,
                branch_if_span: bi2,
                ..
            }),
        ) => {
            let same_pre_write = f1 == f2 && !vb1 && !vb2;
            WriteState::WrittenOnce {
                first: f1,
                first_stmt: s1,
                via_branch: !same_pre_write,
                branch_if_span: if same_pre_write {
                    None
                } else {
                    one_armed_if.or(bi1).or(bi2)
                },
            }
        }
    }
}

/// Returns the canonical base symbol key for a primed identifier `x'`:
/// `Some(base_sym)` when `x` is already interned, or `Some(sym)` when `sym`
/// ends with `'` whose base was never interned; `None` if `sym` is not primed.
#[must_use]
pub(super) fn canonical_primed_sym(interner: &Interner, sym: SymId) -> Option<SymId> {
    primed_base_name(interner, sym)?;
    Some(is_primed_name(interner, sym).unwrap_or(sym))
}

/// Returns the unprimed display spelling for a canonical loop variable symbol.
#[must_use]
pub(super) fn display_var_name(interner: &Interner, sym: SymId) -> &str {
    primed_base_name(interner, sym).unwrap_or_else(|| interner.resolve(sym).unwrap_or("?"))
}

/// Extracts `(root_sym, root_name_expr, is_keyed)` for a mutating method call
/// receiver chain (`x*.m()`, `x.f*.m()`, `grid[i]*.relax()`), iteratively.
#[must_use]
pub(super) fn mut_receiver_info(ast: &AstArena, mut expr: ExprId) -> Option<(SymId, ExprId, bool)> {
    let mut keyed = false;
    loop {
        match ast.expr(expr) {
            Some(Expr::Name(sym)) => return Some((*sym, expr, keyed)),
            Some(Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. }) => {
                expr = *receiver;
            }
            Some(Expr::Index { receiver, .. }) => {
                keyed = true;
                expr = *receiver;
            }
            Some(Expr::Annotated { expr: inner, .. }) => expr = *inner,
            _ => return None,
        }
    }
}

/// Returns `true` iff `cond` statically evaluates to `true` and is NOT protected
/// by `@cryptosafe` constant-time rules (so an implicit `else` is dead).
#[must_use]
pub(super) fn is_cond_static_true(env: &TypeEnv, site: ExprId, cond: ExprId) -> bool {
    if env.effects.dead_branches.requires_constant_time(site)
        || env.effects.dead_branches.requires_constant_time(cond)
    {
        return false;
    }
    is_type_pure_bool_lit(env, cond, true)
}

/// Returns `true` iff `cond` statically evaluates to `false` and is NOT
/// protected by `@cryptosafe` constant-time rules.
#[must_use]
pub(super) fn is_cond_static_false(env: &TypeEnv, site: ExprId, cond: ExprId) -> bool {
    if env.effects.dead_branches.requires_constant_time(site)
        || env.effects.dead_branches.requires_constant_time(cond)
    {
        return false;
    }
    is_type_pure_bool_lit(env, cond, false)
}

fn is_type_pure_bool_lit(env: &TypeEnv, expr: ExprId, expected: bool) -> bool {
    let target = if expected {
        env.arena.bool_true
    } else {
        env.arena.bool_false
    };
    let Some(ty) = env.expr_types.get(expr.0).copied() else {
        return false;
    };
    if ty == target {
        return true;
    }
    let Some(TypeNode::Union(members)) = env.arena.get(ty) else {
        return false;
    };
    let mut saw_target = false;
    for &m in members {
        if m == target {
            saw_target = true;
        } else if !matches!(env.arena.get(m), Some(TypeNode::Atom(_))) {
            return false;
        }
    }
    saw_target
}

/// Returns `true` iff `expr` can produce a non-atom normal value (rather than
/// unconditionally failing with atoms or diverging with `never`).
#[must_use]
pub(super) fn expr_can_succeed_normally(env: &TypeEnv, expr: ExprId) -> bool {
    let Some(ty) = env.expr_types.get(expr.0).copied() else {
        return true;
    };
    if ty == env.arena.never {
        return false;
    }
    match env.arena.get(ty) {
        Some(TypeNode::Atom(_)) => false,
        Some(TypeNode::Union(members)) => members
            .iter()
            .any(|&m| m != env.arena.never && !matches!(env.arena.get(m), Some(TypeNode::Atom(_)))),
        _ => true,
    }
}
