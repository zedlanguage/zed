//! Wildcard and bare-expression discard failure-atom preservation.
//!
//! Per normative failure-as-data semantics (`design/03-01` & `design/06-04 §4.3`),
//! discarding an expression via `_ = e;`, `a, _ = e;`, or bare `e;` never drops
//! unhandled loose failure atoms:
//! - Inside a block, loose atoms from discarded bindings/statements propagate
//!   into the enclosing block's inferred result type (and short-circuit at
//!   runtime across all 4 backends).
//! - At module top level (`Decl::Bind`), where no enclosing block exists to catch
//!   propagated atoms, any discarded loose atom is diagnosed immediately via
//!   `E_UNHANDLED_FAILURE`.

use zed_hash::FastHashSet;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Decl, Expr, ExprId, Stmt};
use zed_types::{
    Carrier, TypeArena, TypeId, TypeNode, atom_tags, extract_atoms, has_atoms, project_tuple_elem,
    without_atoms,
};

use crate::elab::block_plan::expr_always_returns;
use crate::elab::unwrap_annotated;
use crate::env::TypeEnv;
use crate::failure::{CheckExpectation, check_subtype_with_repairs};
use crate::infer::CheckInputs;

/// Returns `true` when `ty` explicitly contains loose failure atoms (concrete
/// atom tags or `#_`, including inside `Union`, `Inter`, `Diff`, and `Mu`),
/// excluding the unconstrained top type `any` and pure non-atom negations.
#[must_use]
pub(crate) fn has_explicit_loose_atoms(arena: &TypeArena, ty: TypeId) -> bool {
    if !has_atoms(arena, ty) || ty == arena.any {
        return false;
    }
    if !atom_tags(arena, ty).is_empty() {
        return true;
    }
    let mut visited: FastHashSet<TypeId> = FastHashSet::default();
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        if !arena.carriers(cur).contains(Carrier::Atom) || !visited.insert(cur) {
            continue;
        }
        let Some(node) = arena.get(cur) else {
            continue;
        };
        match node {
            TypeNode::AnyAtom => return true,
            TypeNode::Union(items) | TypeNode::Inter(items) => {
                stack.extend(items.iter().copied());
            }
            TypeNode::Diff(lhs, _) => stack.push(*lhs),
            TypeNode::Mu { .. } => {
                if let Some(unfolded) = arena.unfolded_mu(cur) {
                    stack.push(unfolded);
                }
            }
            _ => {}
        }
    }
    false
}

/// Extracts explicit loose atoms from `ty` (`never` when none are present).
pub(crate) fn loose_atoms_of(arena: &mut TypeArena, ty: TypeId) -> TypeId {
    if !has_explicit_loose_atoms(arena, ty) {
        return arena.never;
    }
    extract_atoms(arena, ty)
}

/// Collects all loose failure atoms discarded by direct statements of `block_id`
/// (`_ = e;`, wildcard slots of `a, _ = e;`, and bare `e;`) up to the first
/// unconditionally diverging statement.
pub(crate) fn collect_discarded_block_atoms(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    block_id: ExprId,
) -> TypeId {
    let Some(Expr::Block { stmts, .. }) = inputs.ast.expr(block_id) else {
        return env.arena.never;
    };
    let mut acc = env.arena.never;
    for &sid in stmts {
        let Some(stmt) = inputs.ast.stmt(sid) else {
            continue;
        };
        match stmt {
            Stmt::Return(_) | Stmt::Break => break,
            Stmt::Expr(e) => {
                if let Some(ty) = env.expr_types.get(e.0).copied() {
                    let atoms = loose_atoms_of(&mut env.arena, ty);
                    if atoms != env.arena.never {
                        acc = env.arena.union([acc, atoms]);
                    }
                }
                if expr_always_returns(inputs.ast, *e) {
                    break;
                }
            }
            Stmt::Bind { targets, value, .. } => {
                let Some(rhs_ty) = env.expr_types.get(value.0).copied() else {
                    continue;
                };
                let atoms = discarded_bind_atoms(&mut env.arena, targets, rhs_ty);
                if atoms != env.arena.never {
                    acc = env.arena.union([acc, atoms]);
                }
            }
            Stmt::Decl(raw_did) => {
                let inner_id = unwrap_annotated(inputs.ast, *raw_did);
                match inputs.ast.decl(inner_id) {
                    Some(Decl::Expr(e)) => {
                        if let Some(ty) = env.expr_types.get(e.0).copied() {
                            let atoms = loose_atoms_of(&mut env.arena, ty);
                            if atoms != env.arena.never {
                                acc = env.arena.union([acc, atoms]);
                            }
                        }
                        if expr_always_returns(inputs.ast, *e) {
                            break;
                        }
                    }
                    Some(Decl::Bind { targets, value, .. }) => {
                        if let Some(rhs_ty) = env.expr_types.get(value.0).copied() {
                            let atoms = discarded_bind_atoms(&mut env.arena, targets, rhs_ty);
                            if atoms != env.arena.never {
                                acc = env.arena.union([acc, atoms]);
                            }
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    acc
}

fn discarded_bind_atoms(arena: &mut TypeArena, targets: &[BindTarget], rhs_ty: TypeId) -> TypeId {
    if targets.len() == 1 {
        return if matches!(targets[0], BindTarget::Wild) {
            loose_atoms_of(arena, rhs_ty)
        } else {
            arena.never
        };
    }
    let arity = targets.len();
    let pure = without_atoms(arena, rhs_ty);
    let mut acc = arena.never;
    for (idx, target) in targets.iter().enumerate() {
        if matches!(target, BindTarget::Wild) {
            let slot_ty = project_tuple_elem(arena, pure, arity, idx);
            let atoms = loose_atoms_of(arena, slot_ty);
            if atoms != arena.never {
                acc = arena.union([acc, atoms]);
            }
        }
    }
    acc
}

/// Binds `targets` to `ty` inside a block (`in_block = true`) or at top level
/// (`in_block = false`), enforcing tuple destructuring arity and top-level
/// wildcard failure-atom rejection.
pub(crate) fn bind_targets_inner(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[BindTarget],
    ty: TypeId,
    val_expr: Option<ExprId>,
    stmt_span: Span,
    in_block: bool,
) {
    if !in_block {
        reject_top_level_wildcard_atoms(env, inputs, targets, ty, val_expr, stmt_span);
    }
    if targets.len() == 1 {
        if let BindTarget::Name(sym) = targets[0]
            && let Some(def_id) = env.binder_def(sym, stmt_span)
        {
            env.set_def_type(def_id, ty);
            env.bind_scope_sym(sym, def_id);
            if let Some(ve) = val_expr {
                env.orders.bind_def_from_expr(def_id, ve);
            }
        }
        return;
    }
    let arity = targets.len();
    let expected_tup = env.arena.tuple(vec![env.arena.any; arity]);
    let vspan = val_expr
        .and_then(|e| inputs.ast.expr_span(e))
        .unwrap_or(stmt_span);
    let _ = check_subtype_with_repairs(
        env,
        inputs.interner,
        inputs.source,
        ty,
        CheckExpectation {
            expected: expected_tup,
            expr_id: val_expr,
            span: vspan,
            annot_span: None,
            context: "tuple destructuring type mismatch",
            is_return: false,
        },
    );
    let pure = without_atoms(&mut env.arena, ty);
    for (i, target) in targets.iter().enumerate() {
        if let BindTarget::Name(sym) = *target
            && let Some(def_id) = env.binder_def(sym, stmt_span)
        {
            let sub = project_tuple_elem(&mut env.arena, pure, arity, i);
            env.set_def_type(def_id, sub);
            env.bind_scope_sym(sym, def_id);
        }
    }
}

/// Rejects unhandled loose failure atoms discarded at module top level
/// (`Decl::Bind` with `_ = e;` or `a, _ = e;`), where no enclosing block exists
/// to propagate or handle them.
pub(crate) fn reject_top_level_wildcard_atoms(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[BindTarget],
    ty: TypeId,
    val_expr: Option<ExprId>,
    stmt_span: Span,
) {
    let vspan = val_expr
        .and_then(|e| inputs.ast.expr_span(e))
        .unwrap_or(stmt_span);
    let not_atom = env.arena.neg(env.arena.any_atom);
    if targets.len() == 1 {
        if matches!(targets[0], BindTarget::Wild) && has_explicit_loose_atoms(&env.arena, ty) {
            let _ = check_subtype_with_repairs(
                env,
                inputs.interner,
                inputs.source,
                ty,
                CheckExpectation {
                    expected: not_atom,
                    expr_id: val_expr,
                    span: vspan,
                    annot_span: None,
                    context: "wildcard discard drops unhandled failure atom",
                    is_return: false,
                },
            );
        }
        return;
    }
    let arity = targets.len();
    let pure = without_atoms(&mut env.arena, ty);
    for (idx, target) in targets.iter().enumerate() {
        if !matches!(target, BindTarget::Wild) {
            continue;
        }
        let slot_ty = project_tuple_elem(&mut env.arena, pure, arity, idx);
        if has_explicit_loose_atoms(&env.arena, slot_ty) {
            let _ = check_subtype_with_repairs(
                env,
                inputs.interner,
                inputs.source,
                slot_ty,
                CheckExpectation {
                    expected: not_atom,
                    expr_id: val_expr,
                    span: vspan,
                    annot_span: None,
                    context: "wildcard tuple slot drops unhandled failure atom",
                    is_return: false,
                },
            );
        }
    }
}
