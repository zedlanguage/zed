//! Iterative checking for block-local and top-level `IndexedDef` families:
//! key domain typing, speculative `TrialTx` carrier widening, non-key `*.`
//! rejection, `O(w log w)` piecewise disjointness, and bounded morphism
//! synthesis (`design/03-04 §4.1–§4.2, §4.6`, `design/04-01 §3.2`).

#[path = "indexed_top.rs"]
mod indexed_top;

use zed_domains::Interval;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BoundaryItem, Decl, DeclId, ExprId, IndexKey, StmtId};
use zed_types::{TypeId, TypeNode, is_subtype};

use crate::env::TypeEnv;
use crate::gen_check::boundary_expr::{expr_mentions_sym, extract_const_range_interval};
use crate::gen_check::disjoint::{
    DisjointnessProof, E_GEN_UNPROVED_DISJOINTNESS, PiecewiseDomain, check_piecewise_disjointness,
};
use crate::gen_check::disjoint_ast::{
    E_GEN_NON_INJECTIVE_MUT_KEY, extract_piecewise_domain, find_non_injective_mut_calls,
};
use crate::gen_check::indexed_bounds::check_indexed_def_boundaries;
use crate::gen_check::loop_init::widen_carrier_type;
use crate::gen_check::state::{GenFrame, GenUndo, IndexedDefState};
use crate::gen_check::widen::{
    publish_family_morphism, synthesize_indexed_morphism, widen_gen_carrier,
};
use crate::gen_check::{
    E_GEN_NON_DISJOINT_MUT, E_GEN_PIECEWISE_COLLISION, IndexedDefKey, IndexedDefPlan,
    emit_gen_error, emit_gen_error_with_note,
};
use crate::infer::{CheckInputs, CheckMode, Step};

pub(crate) use self::indexed_top::check_top_level_indexed_defs;

/// Enters a block-local `Stmt::IndexedDef`.
#[expect(
    clippy::too_many_arguments,
    reason = "indexed-def entry threads statement handle, name, keys, value, boundaries, and worklist"
)]
pub(crate) fn enter_stmt_indexed_def(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    sid: StmtId,
    name: SymId,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    span: Span,
    work: &mut Vec<Step>,
) {
    let def_id = env.binder_def(name, span);
    let self_rec = expr_mentions_sym(inputs.ast, value, name);
    enter_indexed_def_common(
        env,
        IndexedDefKey::Stmt(sid),
        (name, false, def_id, self_rec),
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
    let self_rec = expr_mentions_sym(inputs.ast, *value, *name);
    enter_indexed_def_common(
        env,
        IndexedDefKey::Decl(decl_id),
        (*name, *local, def_id, self_rec),
        (keys, *value, boundaries),
        work,
    );
}

fn enter_indexed_def_common(
    env: &mut TypeEnv,
    key: IndexedDefKey,
    meta: (SymId, bool, Option<DefId>, bool),
    parts: (&[IndexKey], ExprId, &[BoundaryItem]),
    work: &mut Vec<Step>,
) {
    let (name, local, def_id, self_recursive) = meta;
    let (keys, value, boundaries) = parts;
    let scope_mark = env.begin_tx();
    let prelim = prelim_morphism_type(env, keys.len().max(1), env.arena.any);
    bind_indexed_prelim_defs(env, name, def_id, prelim);
    bind_index_key_vars(env, keys);
    for b in boundaries {
        bind_index_key_vars(env, &b.keys);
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
            self_recursive,
            base_val_ty: env.arena.never,
            cur_val_ty: env.arena.never,
            trial_mark: scope_mark,
            gen_log_mark: 0,
            round: 0,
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

pub(super) fn bind_index_key_vars(env: &mut TypeEnv, keys: &[IndexKey]) {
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
}

pub(super) fn bind_indexed_prelim_defs(
    env: &mut TypeEnv,
    name: SymId,
    def_id: Option<DefId>,
    prelim: TypeId,
) {
    let scope = env.gen_plans.current_block();
    let prior_len = env
        .gen_plans
        .family_types
        .get(&(scope, name))
        .map_or(0, |info| info.defs.len());
    for idx in 0..prior_len {
        if let Some(&d) = env
            .gen_plans
            .family_types
            .get(&(scope, name))
            .and_then(|info| info.defs.get(idx))
        {
            env.set_def_type(d, prelim);
        }
    }
    if let Some(did) = def_id {
        env.set_def_type(did, prelim);
        env.bind_scope_sym(name, did);
    }
}

pub(super) fn seed_indexed_carriers(
    env: &mut TypeEnv,
    name: SymId,
    boundary_tys: &[TypeId],
) -> (TypeId, TypeId) {
    let scope = env.gen_plans.current_block();
    let mut parts = Vec::with_capacity(boundary_tys.len() + 1);
    if let Some(info) = env.gen_plans.family_types.get(&(scope, name)) {
        parts.push(info.val_ty);
    }
    parts.extend(boundary_tys.iter().copied());
    let base_val_ty = if parts.is_empty() {
        env.arena.never
    } else {
        env.arena.union(parts)
    };
    let cur_val_ty = if base_val_ty == env.arena.never {
        env.arena.int_ty
    } else {
        widen_carrier_type(&mut env.arena, base_val_ty)
    };
    (base_val_ty, cur_val_ty)
}

/// Phase 2 of `IndexedDef`: seeds the recursive family binder from prior pieces
/// and widened boundary carrier types before checking `value` in a `TrialTx`.
pub(crate) fn finish_indexed_boundaries(
    env: &mut TypeEnv,
    _inputs: &CheckInputs<'_>,
    mut state: IndexedDefState,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let b_start = vals.len().saturating_sub(state.boundary_val_count);
    let boundary_tys: Vec<TypeId> = vals.drain(b_start..).collect();
    let (base_val_ty, cur_val_ty) = seed_indexed_carriers(env, state.name, &boundary_tys);
    state.base_val_ty = base_val_ty;
    state.cur_val_ty = cur_val_ty;
    let prelim = prelim_morphism_type(env, state.keys.len().max(1), cur_val_ty);
    bind_indexed_prelim_defs(env, state.name, state.def_id, prelim);

    state.trial_mark = env.begin_tx();
    state.gen_log_mark = env.gen_plans.trial_log.len();
    state.round = 0;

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

/// Finishes checking an `IndexedDef`, widening self-referencing value carriers
/// via `TrialTx` (`<= 3` rounds) before checking boundaries, disjointness, and
/// publishing exact bounded morphism types.
pub(crate) fn finish_indexed_def(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    mut state: IndexedDefState,
    b_tys: Vec<TypeId>,
    work: &mut Vec<Step>,
    vals: &mut Vec<TypeId>,
) {
    let rhs_ty = vals.pop().unwrap_or(env.arena.any);

    if state.self_recursive && state.round < 3 {
        let raw_next = env.arena.union([state.base_val_ty, rhs_ty]);
        if !is_subtype(&env.arena, raw_next, state.cur_val_ty).unwrap_or(false) {
            let widened =
                widen_gen_carrier(&mut env.arena, state.cur_val_ty, raw_next, state.round);
            if widened != state.cur_val_ty {
                env.rollback_tx(state.trial_mark);
                env.gen_plans.rollback_trial_log(state.gen_log_mark);
                state.cur_val_ty = widened;
                let prelim = prelim_morphism_type(env, state.keys.len().max(1), widened);
                bind_indexed_prelim_defs(env, state.name, state.def_id, prelim);
                state.trial_mark = env.begin_tx();
                state.gen_log_mark = env.gen_plans.trial_log.len();
                state.round += 1;
                let val_expr = state.value;
                let resume_at = work.len();
                env.gen_plans.frames.push(GenFrame::FinishIndexedDef {
                    resume_at,
                    state: Box::new(state),
                    boundary_tys: b_tys,
                });
                work.push(Step::EnterExpr {
                    id: val_expr,
                    mode: CheckMode::Synth,
                });
                return;
            }
        }
    }

    env.commit_tx(state.trial_mark);
    finalize_indexed_def_plan(env, inputs, state, b_tys, rhs_ty);
}

pub(super) fn finalize_indexed_def_plan(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: IndexedDefState,
    b_tys: Vec<TypeId>,
    rhs_ty: TypeId,
) {
    let bound_key_specs: Vec<(SymId, Option<DefId>, TypeId)> = state
        .keys
        .iter()
        .filter_map(|k| match *k {
            IndexKey::Bound { name, iter, span } => {
                let kdef = env.binder_def(name, span);
                let kty = extract_const_range_interval(inputs.ast, inputs.interner, iter)
                    .filter(|&(lo, hi)| lo <= hi)
                    .map(|(lo, hi)| env.arena.int_interval(Interval::from_i64(lo, hi)))
                    .or_else(|| kdef.and_then(|d| env.def_types.get(d).copied()))
                    .unwrap_or(env.arena.int_ty);
                Some((name, kdef, kty))
            }
            IndexKey::Expr { .. } => None,
        })
        .collect();
    let bound_keys: Vec<SymId> = bound_key_specs.iter().map(|&(s, _, _)| s).collect();

    if indexed_domain_may_exceed_one(inputs.ast, inputs.interner, &state.keys) {
        for v in find_non_injective_mut_calls(env, inputs, state.value, &bound_key_specs) {
            if v.unindexed {
                emit_gen_error(
                    env,
                    E_GEN_NON_DISJOINT_MUT,
                    v.span,
                    "mutating `*.` call inside indexed definition does not depend on the loop key"
                        .to_owned(),
                );
            } else {
                emit_gen_error_with_note(
                    env,
                    E_GEN_NON_INJECTIVE_MUT_KEY,
                    v.span,
                    format!(
                        "mutating `*.` call inside indexed definition has non-injective key map: {}",
                        v.reason
                    ),
                    "use an injective key map (identity, affine `a*i + b`, monotone, bit-swizzle, or `@injective`) or declare `with reducer(...)`".to_owned(),
                );
            }
        }
    }

    let (boundary_1d, multi_dim_obligations) =
        check_indexed_def_boundaries(env, inputs, &state, &bound_keys);

    let disjointness = check_family_piecewise(env, inputs, &state);
    env.rollback_branch_narrowings(state.scope_mark);

    let mut val_parts = Vec::with_capacity(b_tys.len() + 1);
    val_parts.push(rhs_ty);
    val_parts.extend(b_tys);
    let val_ty = env.arena.union(val_parts);
    let (key_ty, piece_morph) = synthesize_indexed_morphism(env, inputs, &state.keys, val_ty);
    let scope = env.gen_plans.current_block();
    let morphism_ty =
        publish_family_morphism(env, scope, state.name, state.def_id, piece_morph, val_ty);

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
    let axes: Vec<PiecewiseDomain> = state
        .keys
        .iter()
        .map(|&k| extract_piecewise_domain_with_env(env, inputs, k))
        .collect();
    let key = (env.gen_plans.current_block(), state.name);
    if env.in_tx() {
        env.gen_plans.trial_log.push(GenUndo::PopFamilyPiece(key));
    }
    let entry = env.gen_plans.family_pieces.entry(key).or_default();
    entry.push(axes);
    let has_reducer = matches!(
        inputs.ast.expr(state.value),
        Some(zed_syntax::ast::Expr::WithFacet { facet, .. })
            if inputs.interner.resolve(*facet) == Some("reducer")
    );
    let proof = if has_reducer {
        DisjointnessProof::ArbitratedByReducer
    } else if entry.iter().all(|p| p.len() == 1) {
        let flat: Vec<_> = entry.iter().map(|p| p[0]).collect();
        check_piecewise_disjointness(&flat, false)
    } else {
        crate::gen_check::disjoint::check_multi_dim_piecewise_disjointness(entry)
    };
    let fname = inputs.interner.resolve(state.name).unwrap_or("?");
    match proof {
        DisjointnessProof::Collision(ref cols) => {
            if let Some(c) = cols.last() {
                emit_gen_error(
                    env,
                    E_GEN_PIECEWISE_COLLISION,
                    c.second_span,
                    format!("overlapping piecewise domains for family `{fname}`"),
                );
            }
        }
        DisjointnessProof::RequiresAssertEmpty(ref obs) => {
            if let Some(&(_, second_span)) = obs.last() {
                emit_gen_error_with_note(
                    env,
                    E_GEN_UNPROVED_DISJOINTNESS,
                    second_span,
                    format!("cannot statically prove piecewise domains disjoint for family `{fname}`"),
                    "add `#assertEmpty`, refine the piecewise key domains to statically disjoint intervals/residues, or declare `with reducer(...)`".to_owned(),
                );
            }
        }
        DisjointnessProof::Disjoint | DisjointnessProof::ArbitratedByReducer => {}
    }
    proof
}

fn extract_piecewise_domain_with_env(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    key: IndexKey,
) -> PiecewiseDomain {
    let raw = extract_piecewise_domain(inputs.ast, inputs.interner, key, None);
    if !matches!(raw, PiecewiseDomain::Arbitrary { .. }) {
        return raw;
    }
    let span = key.span();
    let expr_id = match key {
        IndexKey::Expr { expr, .. } => expr,
        IndexKey::Bound { iter, .. } => iter,
    };
    let ty = env.expr_types.get(expr_id.0).copied().or_else(|| {
        if let Some(Resolution::Single(d)) = inputs.resolved.expr_resolution(expr_id) {
            env.def_types.get(*d).copied()
        } else {
            None
        }
    });
    if let Some(t) = ty
        && let Some(TypeNode::Int(dom)) = env.arena.get(t)
        && let iv = dom.interval()
        && let (Some(zed_domains::Bound::Finite(lo)), Some(zed_domains::Bound::Finite(hi))) =
            (iv.lo(), iv.hi())
        && let (Some(lo64), Some(hi64)) = (lo.to_i64(), hi.to_i64())
        && lo64 <= hi64
    {
        return PiecewiseDomain::Interval {
            lo: lo64,
            hi: hi64,
            span,
            arm: None,
        };
    }
    raw
}

fn indexed_domain_may_exceed_one(arena: &AstArena, interner: &Interner, keys: &[IndexKey]) -> bool {
    keys.iter().any(|k| {
        matches!(*k, IndexKey::Bound { iter, .. }
            if extract_const_range_interval(arena, interner, iter)
                .is_none_or(|(lo, hi)| hi.saturating_sub(lo) >= 1))
    })
}

pub(super) fn prelim_morphism_type(env: &mut TypeEnv, dims: usize, val_ty: TypeId) -> TypeId {
    let mut cur = val_ty;
    for _ in 0..dims {
        cur = env.arena.morphism(env.arena.int_ty, cur, false);
    }
    cur
}
