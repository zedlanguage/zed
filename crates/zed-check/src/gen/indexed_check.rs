//! Iterative checking for block-local and top-level `IndexedDef` families:
//! key domain typing, non-key `*.` rejection, `O(w log w)` piecewise
//! disjointness, and morphism type synthesis (`design/03-04 §4.1–§4.2, §4.6`).

use zed_domains::Interval;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BoundaryItem, Decl, DeclId, ExprId, IndexKey, StmtId};
use zed_types::TypeId;

use crate::env::{TypeEnv, TypedUnit};
use crate::gen_check::boundary_expr::{
    extract_const_range_interval, extract_index_key_const_interval,
};
use crate::gen_check::disjoint::{DisjointnessProof, check_piecewise_disjointness};
use crate::gen_check::disjoint_ast::{extract_piecewise_domain, find_non_key_mut_calls};
use crate::gen_check::indexed_bounds::check_indexed_def_boundaries;
use crate::gen_check::loop_init::widen_carrier_type;
use crate::gen_check::state::{GenFrame, IndexedDefState};
use crate::gen_check::{
    E_GEN_NON_DISJOINT_MUT, E_GEN_PIECEWISE_COLLISION, IndexedDefKey, IndexedDefPlan,
    emit_gen_error,
};
use crate::infer::{CheckInputs, CheckMode, FnContext, Step, check_expr_iter};

/// Enters a block-local `Stmt::IndexedDef`.
#[expect(
    clippy::too_many_arguments,
    reason = "indexed-def entry threads statement handle, name, keys, value, boundaries, and worklist"
)]
pub(crate) fn enter_stmt_indexed_def(
    env: &mut TypeEnv,
    _inputs: &CheckInputs<'_>,
    sid: StmtId,
    name: SymId,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    span: Span,
    work: &mut Vec<Step>,
) {
    let def_id = env.binder_def(name, span);
    enter_indexed_def_common(
        env,
        IndexedDefKey::Stmt(sid),
        (name, false, def_id, span),
        (keys, value, boundaries),
        work,
    );
}

/// Enters a block-local `Decl::IndexedDef` from `infer_ctrl::exec_stmt`.
pub(crate) fn enter_decl_indexed_def(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    decl_id: DeclId,
    stmt_span: Span,
    work: &mut Vec<Step>,
) {
    let Some(Decl::IndexedDef {
        local,
        name,
        keys,
        value,
        boundaries,
    }) = inputs.ast.decl(decl_id)
    else {
        return;
    };
    let span = inputs.ast.decl_span(decl_id).unwrap_or(stmt_span);
    let def_id = inputs
        .resolved
        .decl_def(decl_id)
        .or_else(|| env.binder_def(*name, span));
    enter_indexed_def_common(
        env,
        IndexedDefKey::Decl(decl_id),
        (*name, *local, def_id, span),
        (keys, *value, boundaries),
        work,
    );
}

fn enter_indexed_def_common(
    env: &mut TypeEnv,
    key: IndexedDefKey,
    meta: (SymId, bool, Option<DefId>, Span),
    parts: (&[IndexKey], ExprId, &[BoundaryItem]),
    work: &mut Vec<Step>,
) {
    let (name, local, def_id, _span) = meta;
    let (keys, value, boundaries) = parts;
    let scope_mark = env.begin_tx();
    if let Some(did) = def_id {
        let prelim = env.arena.morphism(env.arena.int_ty, env.arena.any, false);
        env.set_def_type(did, prelim);
        env.bind_scope_sym(name, did);
    }
    for k in keys {
        if let IndexKey::Bound {
            name: ksym,
            span: kspan,
            ..
        } = *k
            && let Some(kdef) = env.binder_def(ksym, kspan)
        {
            env.set_def_type(kdef, env.arena.int_ty);
            env.bind_scope_sym(ksym, kdef);
        }
    }
    for b in boundaries {
        for k in &b.keys {
            if let IndexKey::Bound {
                name: ksym,
                span: kspan,
                ..
            } = *k
                && let Some(kdef) = env.binder_def(ksym, kspan)
            {
                env.set_def_type(kdef, env.arena.int_ty);
                env.bind_scope_sym(ksym, kdef);
            }
        }
    }
    let resume_at = work.len();
    env.gen_plans.frames.push(GenFrame::AfterIndexedBoundaries {
        resume_at,
        state: Box::new(IndexedDefState {
            key,
            name,
            local,
            keys: keys.to_vec(),
            value,
            boundaries: boundaries.to_vec(),
            def_id,
            scope_mark,
            boundary_val_count: boundaries.len(),
        }),
    });
    for b in boundaries.iter().rev() {
        work.push(Step::EnterExpr {
            id: b.value,
            mode: CheckMode::Synth,
        });
    }
    for k in keys.iter().rev() {
        let iter_expr = match *k {
            IndexKey::Bound { iter, .. } => iter,
            IndexKey::Expr { expr, .. } => expr,
        };
        work.push(Step::PopDiscard);
        work.push(Step::EnterExpr {
            id: iter_expr,
            mode: CheckMode::Synth,
        });
    }
}

/// Phase 2 of `IndexedDef`: seeds the recursive family binder from the widened
/// boundary carrier type (e.g., `int -> int` or `int -> (int -> int)`) before
/// typechecking the recursive body expression `value`.
pub(crate) fn finish_indexed_boundaries(
    env: &mut TypeEnv,
    state: IndexedDefState,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let b_start = vals.len().saturating_sub(state.boundary_val_count);
    let boundary_tys: Vec<TypeId> = vals.drain(b_start..).collect();
    if let Some(did) = state.def_id {
        let prelim_val = if boundary_tys.is_empty() {
            env.arena.int_ty
        } else {
            let u = env.arena.union(boundary_tys.clone());
            widen_carrier_type(&mut env.arena, u)
        };
        let prelim =
            nested_morphism_type(env, state.keys.len().max(1), env.arena.int_ty, prelim_val);
        env.set_def_type(did, prelim);
    }
    let val_expr = state.value;
    let resume_at = work.len();
    env.gen_plans.frames.push(GenFrame::FinishIndexedDef {
        resume_at,
        state: Box::new(state),
        boundary_tys,
    });
    work.push(Step::EnterExpr {
        id: val_expr,
        mode: CheckMode::Synth,
    });
}

/// Finishes checking an `IndexedDef` (boundary coverage, non-key `*.`,
/// piecewise disjointness, and morphism type synthesis).
pub(crate) fn finish_indexed_def(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: IndexedDefState,
    b_tys: Vec<TypeId>,
    vals: &mut Vec<TypeId>,
) {
    let rhs_ty = vals.pop().unwrap_or(env.arena.any);

    let bound_keys: Vec<SymId> = state
        .keys
        .iter()
        .filter_map(|k| match *k {
            IndexKey::Bound { name, .. } => Some(name),
            IndexKey::Expr { .. } => None,
        })
        .collect();

    if indexed_domain_may_exceed_one(inputs.ast, inputs.interner, &state.keys) {
        for v in find_non_key_mut_calls(inputs.ast, state.value, &bound_keys) {
            emit_gen_error(
                env,
                E_GEN_NON_DISJOINT_MUT,
                v.span,
                "mutating `*.` call inside indexed definition does not depend on the loop key"
                    .to_owned(),
            );
        }
    }

    let (boundary_1d, multi_dim_obligations) =
        check_indexed_def_boundaries(env, inputs, &state, &bound_keys);

    let disjointness = check_family_piecewise(env, inputs, &state);
    env.rollback_branch_narrowings(state.scope_mark);

    let mut val_parts = vec![rhs_ty];
    val_parts.extend(b_tys);
    let val_ty = env.arena.union(val_parts);
    let key_ty = indexed_key_type(env, inputs, &state.keys);
    let morphism_ty = nested_morphism_type(env, state.keys.len().max(1), key_ty, val_ty);
    if let Some(did) = state.def_id {
        env.set_def_type(did, morphism_ty);
    }

    env.gen_plans.indexed_defs.insert(
        state.key,
        IndexedDefPlan {
            name: state.name,
            local: state.local,
            dims: state.keys.len(),
            key_ty,
            value_ty: val_ty,
            morphism_ty,
            boundary_1d,
            multi_dim_obligations,
            disjointness,
        },
    );
}

fn check_family_piecewise(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &IndexedDefState,
) -> DisjointnessProof {
    if state.keys.is_empty() {
        return DisjointnessProof::Disjoint;
    }
    let axes: Vec<crate::gen_check::PiecewiseDomain> = state
        .keys
        .iter()
        .map(|&k| extract_piecewise_domain(inputs.ast, inputs.interner, k, None))
        .collect();
    let scope = env.gen_plans.current_block();
    let entry = env
        .gen_plans
        .family_pieces
        .entry((scope, state.name))
        .or_default();
    entry.push(axes);
    let proof = if entry.iter().all(|p| p.len() == 1) {
        let flat: Vec<_> = entry.iter().map(|p| p[0]).collect();
        check_piecewise_disjointness(&flat, false)
    } else {
        crate::gen_check::disjoint::check_multi_dim_piecewise_disjointness(entry)
    };
    if let DisjointnessProof::Collision(ref cols) = proof
        && let Some(c) = cols.last()
    {
        let fname = inputs.interner.resolve(state.name).unwrap_or("?");
        emit_gen_error(
            env,
            E_GEN_PIECEWISE_COLLISION,
            c.second_span,
            format!("overlapping piecewise domains for family `{fname}`"),
        );
    }
    proof
}

fn indexed_domain_may_exceed_one(arena: &AstArena, interner: &Interner, keys: &[IndexKey]) -> bool {
    for k in keys {
        if let IndexKey::Bound { iter, .. } = *k {
            if let Some((lo, hi)) = extract_const_range_interval(arena, interner, iter) {
                if hi.saturating_sub(lo) >= 1 {
                    return true;
                }
            } else {
                return true;
            }
        }
    }
    false
}

fn nested_morphism_type(
    env: &mut TypeEnv,
    dims: usize,
    first_key_ty: TypeId,
    val_ty: TypeId,
) -> TypeId {
    let mut cur = val_ty;
    for axis in (0..dims).rev() {
        let k = if axis == 0 {
            first_key_ty
        } else {
            env.arena.int_ty
        };
        cur = env.arena.morphism(k, cur, false);
    }
    cur
}

fn indexed_key_type(env: &mut TypeEnv, inputs: &CheckInputs<'_>, keys: &[IndexKey]) -> TypeId {
    if let [first] = keys
        && let Some((lo, hi)) =
            extract_index_key_const_interval(inputs.ast, inputs.interner, *first)
        && lo <= hi
    {
        return env.arena.int_interval(Interval::from_i64(lo, hi));
    }
    env.arena.int_ty
}

/// Checks all top-level `Decl::IndexedDef` items after `infer_decl::check_unit`
/// (strict `O(1)` early return when the unit contains no top-level `IndexedDef`).
pub(crate) fn check_top_level_indexed_defs(
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
    source: Option<&str>,
) {
    let mut top_indexed: Vec<DeclId> = Vec::new();
    for &raw_id in top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
            did = *decl;
        }
        if matches!(ast.decl(did), Some(Decl::IndexedDef { .. })) {
            top_indexed.push(did);
        }
    }
    if top_indexed.is_empty() {
        return;
    }

    let mut env = TypeEnv::new(resolved, interner);
    crate::gen_check::indexed_bounds::swap_typed_unit_tables(typed, &mut env);
    let inputs = CheckInputs {
        ast,
        resolved,
        interner,
        source,
    };
    crate::gen_check::indexed_bounds::seed_top_fn_sigs(&mut env, &inputs, top_decls);

    for did in top_indexed {
        check_one_top_indexed_def(&mut env, &inputs, did);
    }

    crate::gen_check::indexed_bounds::swap_typed_unit_tables(typed, &mut env);
    for d in env.diags {
        typed.diags.push(d);
    }
}

fn check_one_top_indexed_def(env: &mut TypeEnv, inputs: &CheckInputs<'_>, did: DeclId) {
    let Some(Decl::IndexedDef {
        local,
        name,
        keys,
        value,
        boundaries,
    }) = inputs.ast.decl(did)
    else {
        return;
    };
    let def_id = inputs.resolved.decl_def(did);
    let scope_mark = env.begin_tx();
    if let Some(d) = def_id {
        let prelim = env.arena.morphism(env.arena.int_ty, env.arena.any, false);
        env.set_def_type(d, prelim);
        env.bind_scope_sym(*name, d);
    }
    check_and_bind_top_keys(env, inputs, keys);
    for b in boundaries {
        check_and_bind_top_keys(env, inputs, &b.keys);
    }
    let mut b_tys = Vec::with_capacity(boundaries.len());
    for b in boundaries {
        let bty = check_expr_iter(env, inputs, b.value, CheckMode::Synth, FnContext::default());
        b_tys.push(bty);
    }
    if let Some(d) = def_id {
        let prelim_val = if b_tys.is_empty() {
            env.arena.int_ty
        } else {
            let u = env.arena.union(b_tys.clone());
            widen_carrier_type(&mut env.arena, u)
        };
        let prelim = nested_morphism_type(env, keys.len().max(1), env.arena.int_ty, prelim_val);
        env.set_def_type(d, prelim);
    }
    let rhs_ty = check_expr_iter(env, inputs, *value, CheckMode::Synth, FnContext::default());
    let mut vals = vec![rhs_ty];
    finish_indexed_def(
        env,
        inputs,
        IndexedDefState {
            key: IndexedDefKey::Decl(did),
            name: *name,
            local: *local,
            keys: keys.clone(),
            value: *value,
            boundaries: boundaries.clone(),
            def_id,
            scope_mark,
            boundary_val_count: boundaries.len(),
        },
        b_tys,
        &mut vals,
    );
}

fn check_and_bind_top_keys(env: &mut TypeEnv, inputs: &CheckInputs<'_>, keys: &[IndexKey]) {
    for k in keys {
        let expr_id = match *k {
            IndexKey::Bound { iter, .. } => iter,
            IndexKey::Expr { expr, .. } => expr,
        };
        let _ = check_expr_iter(env, inputs, expr_id, CheckMode::Synth, FnContext::default());
        if let IndexKey::Bound {
            name: ksym,
            span: kspan,
            ..
        } = *k
            && let Some(kdef) = env.binder_def(ksym, kspan)
        {
            env.set_def_type(kdef, env.arena.int_ty);
            env.bind_scope_sym(ksym, kdef);
        }
    }
}
