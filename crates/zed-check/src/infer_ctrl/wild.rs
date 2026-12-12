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

use zed_hash::{FastHashMap, FastHashSet};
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

use super::wild_memo::has_explicit_loose_atoms_memo;

/// Returns `true` when `ty` may hold loose failure atoms (concrete atom tags,
/// `#_`, `Any`, or atom-admitting negations such as `!int`, including inside
/// `Union`, `Inter`, `Diff`, and `Mu`), excluding pure non-atom types such as
/// `!#_`.
#[must_use]
pub fn has_explicit_loose_atoms(arena: &TypeArena, ty: TypeId) -> bool {
    if !has_atoms(arena, ty) {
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
        if let Some(node) = arena.get(cur) {
            match node {
                TypeNode::AnyAtom | TypeNode::Any | TypeNode::Neg(_) => return true,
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

enum SlotAtomStep {
    Enter(TypeId),
    FinishUnion { id: TypeId, count: usize },
    FinishInter { id: TypeId, count: usize },
    FinishPass { id: TypeId },
}

struct SlotAtomState {
    memo: FastHashMap<TypeId, bool>,
    elem_memo: FastHashMap<TypeId, bool>,
    visiting: FastHashSet<TypeId>,
    work: Vec<SlotAtomStep>,
    vals: Vec<bool>,
}

impl SlotAtomState {
    fn finish(&mut self, id: TypeId, res: bool) {
        self.visiting.remove(&id);
        self.memo.insert(id, res);
        self.vals.push(res);
    }
}

/// Returns `true` when tuple slot `slot_idx` of `ty` (across `Tuple`, `Union`,
/// `Inter`, `Diff`, `Mu`, `Any`, and `Neg`, mirroring `project_tuple_elem`) may
/// carry explicit loose failure atoms.
#[must_use]
pub fn tuple_slot_has_loose_atoms(
    arena: &TypeArena,
    ty: TypeId,
    arity: usize,
    slot_idx: usize,
) -> bool {
    let mut st = SlotAtomState {
        memo: FastHashMap::default(),
        elem_memo: FastHashMap::default(),
        visiting: FastHashSet::default(),
        work: vec![SlotAtomStep::Enter(ty)],
        vals: Vec::new(),
    };
    while let Some(step) = st.work.pop() {
        match step {
            SlotAtomStep::Enter(id) => enter_slot_atom(arena, id, arity, slot_idx, &mut st),
            SlotAtomStep::FinishUnion { id, count } => {
                let start = st.vals.len() - count;
                let r = st.vals.drain(start..).any(|b| b);
                st.finish(id, r);
            }
            SlotAtomStep::FinishInter { id, count } => {
                let start = st.vals.len() - count;
                let r = st.vals.drain(start..).all(|b| b);
                st.finish(id, r);
            }
            SlotAtomStep::FinishPass { id } => {
                let r = st.vals.last().copied().unwrap_or(false);
                st.visiting.remove(&id);
                st.memo.insert(id, r);
            }
        }
    }
    st.vals.pop().unwrap_or(false)
}

fn enter_slot_atom(
    arena: &TypeArena,
    id: TypeId,
    arity: usize,
    slot_idx: usize,
    st: &mut SlotAtomState,
) {
    if let Some(&res) = st.memo.get(&id) {
        st.vals.push(res);
        return;
    }
    if !st.visiting.insert(id) {
        st.vals.push(false);
        return;
    }
    match arena.get(id) {
        Some(TypeNode::Tuple(elems)) if elems.len() == arity => {
            let elem = elems[slot_idx];
            let res = has_explicit_loose_atoms_memo(arena, elem, &mut st.elem_memo);
            st.finish(id, res);
        }
        Some(TypeNode::Union(arms)) => {
            st.work.push(SlotAtomStep::FinishUnion {
                id,
                count: arms.len(),
            });
            for &a in arms.iter().rev() {
                st.work.push(SlotAtomStep::Enter(a));
            }
        }
        Some(TypeNode::Inter(arms)) => {
            let pos: Vec<TypeId> = arms
                .iter()
                .copied()
                .filter(|&a| !matches!(arena.get(a), Some(TypeNode::Neg(_))))
                .collect();
            if pos.is_empty() {
                st.finish(id, arena.carriers(id).contains(Carrier::Tuple));
            } else {
                st.work.push(SlotAtomStep::FinishInter {
                    id,
                    count: pos.len(),
                });
                for a in pos.into_iter().rev() {
                    st.work.push(SlotAtomStep::Enter(a));
                }
            }
        }
        Some(TypeNode::Diff(lhs, _)) => {
            st.work.push(SlotAtomStep::FinishPass { id });
            st.work.push(SlotAtomStep::Enter(*lhs));
        }
        Some(TypeNode::Mu { .. }) => {
            if let Some(unfolded) = arena.unfolded_mu(id) {
                st.work.push(SlotAtomStep::FinishPass { id });
                st.work.push(SlotAtomStep::Enter(unfolded));
            } else {
                st.finish(id, false);
            }
        }
        Some(TypeNode::Neg(_)) => st.finish(id, arena.carriers(id).contains(Carrier::Tuple)),
        Some(TypeNode::Any) => st.finish(id, true),
        _ => st.finish(id, false),
    }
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
        if let Some(stmt) = inputs.ast.stmt(sid) {
            match stmt {
                Stmt::Return(_) | Stmt::Break => break,
                Stmt::Expr(e) => {
                    acc = union_expr_loose_atoms(env, *e, acc);
                    if expr_always_returns(inputs.ast, *e) {
                        break;
                    }
                }
                Stmt::Bind { targets, value, .. } => {
                    acc = union_bind_discard_atoms(env, targets, *value, acc);
                }
                Stmt::Decl(raw_did) => {
                    let inner_id = unwrap_annotated(inputs.ast, *raw_did);
                    match inputs.ast.decl(inner_id) {
                        Some(Decl::Expr(e)) => {
                            acc = union_expr_loose_atoms(env, *e, acc);
                            if expr_always_returns(inputs.ast, *e) {
                                break;
                            }
                        }
                        Some(Decl::Bind { targets, value, .. }) => {
                            acc = union_bind_discard_atoms(env, targets, *value, acc);
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
    }
    acc
}

fn union_expr_loose_atoms(env: &mut TypeEnv, e: ExprId, acc: TypeId) -> TypeId {
    let atoms = env
        .expr_types
        .get(e.0)
        .copied()
        .map_or(env.arena.never, |ty| loose_atoms_of(&mut env.arena, ty));
    if atoms != env.arena.never {
        env.arena.union([acc, atoms])
    } else {
        acc
    }
}

fn union_bind_discard_atoms(
    env: &mut TypeEnv,
    targets: &[BindTarget],
    value: ExprId,
    acc: TypeId,
) -> TypeId {
    let atoms = env
        .expr_types
        .get(value.0)
        .copied()
        .map_or(env.arena.never, |ty| {
            discarded_bind_atoms(&mut env.arena, targets, ty)
        });
    if atoms != env.arena.never {
        env.arena.union([acc, atoms])
    } else {
        acc
    }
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
                crate::keypath_check::propagate_def_level_names(env, inputs, def_id, ve);
                crate::persist_store_wire::record_store_bind_row_type(env, inputs, def_id, ve);
                crate::ad::wire::record_local_fn_binding(env, inputs, def_id, ve);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tuple_slot_loose_atoms_covers_any_neg_all_neg_inter_and_dag_memo() {
        let mut a = TypeArena::new();
        let boom = a.atom(zed_intern::SymId(9001));
        let int_or_boom = a.union([a.int_ty, boom]);
        let (tup_pure, t_b, tup_boom) = (
            a.tuple([a.int_ty, a.int_ty]),
            a.tuple([a.int_ty, boom]),
            a.tuple([a.int_ty, int_or_boom]),
        );
        let (not_int, not_bool) = (a.neg(a.int_ty), a.neg(a.bool_ty));
        let all_neg_inter = a.inter([not_int, not_bool]);
        assert!(tuple_slot_has_loose_atoms(&a, a.any, 2, 1));
        assert!(tuple_slot_has_loose_atoms(&a, not_int, 2, 1));
        assert!(tuple_slot_has_loose_atoms(&a, all_neg_inter, 2, 1));
        assert!(!tuple_slot_has_loose_atoms(&a, a.int_ty, 2, 1));
        let (p1, p2) = (
            a.union([tup_pure, a.bool_ty]),
            a.union([tup_pure, a.str_ty]),
        );
        let (b1, b2) = (
            a.union([tup_boom, a.bool_ty]),
            a.union([tup_boom, a.str_ty]),
        );
        let (dp, db) = (a.inter([p1, p2]), a.inter([b1, b2]));
        assert!(!tuple_slot_has_loose_atoms(&a, dp, 2, 1));
        assert!(tuple_slot_has_loose_atoms(&a, db, 2, 1));
        let u_b = a.union([tup_pure, t_b, tup_boom]);
        assert!(tuple_slot_has_loose_atoms(&a, u_b, 2, 1));
    }

    #[test]
    fn wild_memo_covers_mu_diff_inter_false_cache_and_diamond() {
        let mut a = TypeArena::new();
        let (v, e1, ap) = (
            a.mu_var(0),
            a.atom(zed_intern::SymId(9011)),
            a.atom_payload(zed_intern::SymId(9012), a.int_ty),
        );
        let d = a.diff(v, a.int_ty);
        let (d1, d2) = (a.diff(d, a.bool_ty), a.diff(d, a.str_ty));
        let (dia, reuse_f) = (a.union([d1, d2]), a.diff(d, a.rat_ty));
        let arr_v = a.array(v);
        let mu_hit = a.union([arr_v, e1]);
        let mu_f = a.mu(None, arr_v).unwrap_or(a.int_ty);
        let mu_t = a.mu(None, mu_hit).unwrap_or(e1);
        let hit = a.union([a.int_ty, ap]);
        let other = a.atom(zed_intern::SymId(9099));
        let not_other = a.neg(other);
        let (hit_w, hit_i) = (a.diff(hit, other), a.inter([hit, not_other]));
        let f_tups: Vec<TypeId> = [dia, d, reuse_f, mu_f]
            .into_iter()
            .map(|s| a.tuple([a.int_ty, s]))
            .collect();
        let f_all = a.union(f_tups);
        assert!(!tuple_slot_has_loose_atoms(&a, f_all, 2, 1));
        for s in [hit, hit_w, hit_i, mu_t, a.any_atom, a.neg(a.int_ty)] {
            let t = a.tuple([a.int_ty, s]);
            assert!(tuple_slot_has_loose_atoms(&a, t, 2, 1));
        }
        let (t_h1, t_h2, t_h3) = (
            a.tuple([a.int_ty, hit]),
            a.tuple([a.bool_ty, hit]),
            a.tuple([a.str_ty, hit_w]),
        );
        let h_all = a.union([t_h1, t_h2, t_h3]);
        assert!(tuple_slot_has_loose_atoms(&a, h_all, 2, 1));
    }
}
