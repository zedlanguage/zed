//! Top-level `Decl::IndexedDef` post-pass checking, `TypedUnit`/`TypeEnv`
//! table swapping, and top-level `FnSig` seeding backing [`super`].

use zed_diag::DiagBag;
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymSet};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, IndexKey};
use zed_types::is_subtype;

use crate::env::{FnSig, ParamSig, TypeEnv, TypedUnit};
use crate::gen_check::IndexedDefKey;
use crate::gen_check::boundary_expr::expr_mentions_sym;
use crate::gen_check::state::IndexedDefState;
use crate::gen_check::widen::widen_gen_carrier;
use crate::infer::{CheckInputs, CheckMode, FnContext, check_expr_iter};
use crate::rec::{push_decl_exprs, push_expr_children_with_owner};

use super::{
    bind_index_key_vars, bind_indexed_prelim_defs, finalize_indexed_def_plan, prelim_morphism_type,
    seed_indexed_carriers,
};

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
    let mut indexed_names = SymSet::new();
    for &raw_id in top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
            did = *decl;
        }
        if let Some(Decl::IndexedDef { name, .. }) = ast.decl(did) {
            top_indexed.push(did);
            let _ = indexed_names.insert(*name);
        }
    }
    if top_indexed.is_empty() {
        return;
    }

    let mut env = TypeEnv::new(resolved, interner);
    swap_typed_unit_tables(typed, &mut env);
    let inputs = CheckInputs {
        ast,
        resolved,
        interner,
        source,
    };
    seed_top_fn_sigs(&mut env, &inputs, top_decls);

    for &did in &top_indexed {
        check_one_top_indexed_def(&mut env, &inputs, did);
    }
    super::flush_scope_piecewise_families(&mut env, &inputs, None);
    let any_rechecked = recheck_dependent_top_decls(
        &mut env,
        &mut typed.diags,
        &inputs,
        top_decls,
        &indexed_names,
    );

    swap_typed_unit_tables(typed, &mut env);
    let had_new_diags = !env.diags.is_empty();
    for d in env.diags {
        typed.diags.push(d);
    }
    if any_rechecked || had_new_diags {
        typed.diags.sort_and_dedup();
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
    let self_recursive = expr_mentions_sym(inputs.ast, *value, *name);
    let scope_mark = env.begin_tx();
    let prelim0 = prelim_morphism_type(env, keys.len().max(1), env.arena.any);
    bind_indexed_prelim_defs(env, *name, def_id, prelim0);
    check_and_bind_top_keys(env, inputs, keys);
    for b in boundaries {
        check_and_bind_top_keys(env, inputs, &b.keys);
    }
    let mut b_tys = Vec::with_capacity(boundaries.len());
    for b in boundaries {
        let bty = check_expr_iter(env, inputs, b.value, CheckMode::Synth, FnContext::default());
        b_tys.push(bty);
    }
    let (base_val_ty, mut cur_val_ty) = seed_indexed_carriers(env, *name, &b_tys);
    let prelim = prelim_morphism_type(env, keys.len().max(1), cur_val_ty);
    bind_indexed_prelim_defs(env, *name, def_id, prelim);

    let mut round = 0usize;
    let rhs_ty = loop {
        let trial_mark = env.begin_tx();
        let gen_log_mark = env.gen_plans.trial_log.len();
        let rty = check_expr_iter(env, inputs, *value, CheckMode::Synth, FnContext::default());
        if self_recursive && round < 3 {
            let raw_next = env.arena.union([base_val_ty, rty]);
            if !is_subtype(&env.arena, raw_next, cur_val_ty).unwrap_or(false) {
                let widened = widen_gen_carrier(&mut env.arena, cur_val_ty, raw_next, round);
                if widened != cur_val_ty {
                    env.rollback_tx(trial_mark);
                    env.gen_plans.rollback_trial_log(gen_log_mark);
                    cur_val_ty = widened;
                    let next_prelim = prelim_morphism_type(env, keys.len().max(1), cur_val_ty);
                    bind_indexed_prelim_defs(env, *name, def_id, next_prelim);
                    round += 1;
                    continue;
                }
            }
        }
        env.commit_tx(trial_mark);
        break rty;
    };

    finalize_indexed_def_plan(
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
            self_recursive,
            base_val_ty,
            cur_val_ty,
            trial_mark: scope_mark,
            gen_log_mark: 0,
            round,
        },
        b_tys,
        rhs_ty,
    );
}

fn check_and_bind_top_keys(env: &mut TypeEnv, inputs: &CheckInputs<'_>, keys: &[IndexKey]) {
    for k in keys {
        let expr_id = match *k {
            IndexKey::Bound { iter, .. } => iter,
            IndexKey::Expr { expr, .. } => expr,
        };
        let _ = check_expr_iter(env, inputs, expr_id, CheckMode::Synth, FnContext::default());
    }
    bind_index_key_vars(env, keys);
}

fn swap_typed_unit_tables(typed: &mut TypedUnit, env: &mut TypeEnv) {
    std::mem::swap(&mut env.arena, &mut typed.arena);
    std::mem::swap(&mut env.def_types, &mut typed.def_types);
    std::mem::swap(&mut env.expr_types, &mut typed.expr_types);
    std::mem::swap(&mut env.selected_calls, &mut typed.selected_calls);
    std::mem::swap(&mut env.struct_defs, &mut typed.structs);
    std::mem::swap(&mut env.ctor_arg_bubbles, &mut typed.ctor_arg_bubbles);
    std::mem::swap(&mut env.call_arg_bubbles, &mut typed.call_arg_bubbles);
    std::mem::swap(&mut env.interp_holes, &mut typed.interp_holes);
    std::mem::swap(&mut env.pat_guard_plans, &mut typed.pat_guard_plans);
    std::mem::swap(&mut env.coll_ops, &mut typed.coll_ops);
    std::mem::swap(&mut env.remaps.plans, &mut typed.remaps);
    std::mem::swap(&mut env.orders, &mut typed.orders);
    std::mem::swap(&mut env.scans, &mut typed.scans);
    std::mem::swap(&mut env.joins, &mut typed.joins);
    std::mem::swap(&mut env.gen_plans, &mut typed.gen_plans);
    std::mem::swap(
        &mut env.resolved_builtin_spans,
        &mut typed.resolved_builtin_spans,
    );
}

fn seed_top_fn_sigs(env: &mut TypeEnv, inputs: &CheckInputs<'_>, top_decls: &[DeclId]) {
    for &raw_id in top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = inputs.ast.decl(did) {
            did = *decl;
        }
        let Some(def_id) = inputs.resolved.decl_def(did) else {
            continue;
        };
        let Some(&fn_ty) = env.def_types.get(def_id) else {
            continue;
        };
        let span = inputs.ast.decl_span(did).unwrap_or_else(Span::synthetic);
        if let Some(Decl::Bind { targets, .. }) = inputs.ast.decl(did) {
            for t in targets {
                if let BindTarget::Name(sym) = *t {
                    env.bind_scope_sym(sym, def_id);
                }
            }
            continue;
        }
        let Some(zed_types::TypeNode::Fn { params: ptys, ret }) = env.arena.get(fn_ty).cloned()
        else {
            continue;
        };
        let (name, ast_params, ast_ret, is_method) = match inputs.ast.decl(did) {
            Some(Decl::Function {
                name,
                params,
                ret_ty,
                ..
            }) => (*name, params, *ret_ty, false),
            Some(Decl::Method {
                name,
                params,
                ret_ty,
                ..
            }) => (*name, params, *ret_ty, true),
            _ => continue,
        };
        let params: Vec<ParamSig> = ptys
            .iter()
            .enumerate()
            .map(|(i, &ty)| {
                let p_idx = if is_method { i.checked_sub(1) } else { Some(i) };
                let p_ast = p_idx.and_then(|idx| ast_params.get(idx));
                ParamSig {
                    name: p_ast.map_or(name, |p| p.name),
                    positional: p_ast.is_none_or(|p| p.positional),
                    ty,
                    has_default: p_ast.is_some_and(|p| p.default.is_some()),
                    span: p_ast.map_or(span, |p| p.span),
                }
            })
            .collect();
        env.fn_sigs.insert(
            def_id,
            FnSig {
                def_id,
                name,
                params,
                ret_ty: ret,
                is_method,
                is_prelude: false,
                span,
                ret_span: ast_ret.and_then(|tid| inputs.ast.type_span(tid)),
            },
        );
        if !is_method {
            env.bind_scope_sym(name, def_id);
        }
    }
    crate::ufcs::index_ufcs_candidates(env);
}

fn recheck_dependent_top_decls(
    env: &mut TypeEnv,
    prior_diags: &mut DiagBag,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
    indexed_names: &SymSet,
) -> bool {
    let mut dirty_syms = indexed_names.clone();
    let mut rechecked: FastHashSet<DeclId> = FastHashSet::default();
    for _ in 0..2 {
        let mut progress = false;
        for &raw_id in top_decls {
            let inner = unwrap_annotated_decl(inputs.ast, raw_id);
            if matches!(inputs.ast.decl(inner), Some(Decl::IndexedDef { .. }))
                || rechecked.contains(&raw_id)
            {
                continue;
            }
            let Some(decl_exprs) = collect_dependent_decl_exprs(inputs.ast, raw_id, &dirty_syms)
            else {
                continue;
            };
            rechecked.insert(raw_id);
            progress = true;
            if let Some(dspan) = inputs.ast.decl_span(raw_id) {
                prune_diags_in_span(prior_diags, dspan);
            }
            env.gen_plans
                .family_pieces
                .retain(|&(blk, _), _| !blk.is_some_and(|b| decl_exprs.contains(&b)));
            env.gen_plans
                .family_types
                .retain(|&(blk, _), _| !blk.is_some_and(|b| decl_exprs.contains(&b)));
            let def_id = inputs.resolved.decl_def(inner);
            let prev_ty = def_id.and_then(|d| env.def_types.get(d).copied());
            reset_unannotated_callable_ret(env, inputs.ast, inner, def_id);
            crate::infer_decl::check_top_decl(env, inputs, raw_id);
            if def_id.and_then(|d| env.def_types.get(d).copied()) != prev_ty {
                record_decl_dirty_syms(inputs.ast, inner, &mut dirty_syms);
            }
        }
        if !progress {
            break;
        }
    }
    !rechecked.is_empty()
}

fn unwrap_annotated_decl(ast: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    id
}

fn reset_unannotated_callable_ret(
    env: &mut TypeEnv,
    ast: &AstArena,
    inner: DeclId,
    def_id: Option<DefId>,
) {
    let unannotated = matches!(
        ast.decl(inner),
        Some(Decl::Function { ret_ty: None, .. } | Decl::Method { ret_ty: None, .. })
    );
    if unannotated
        && let Some(d) = def_id
        && let Some(sig) = env.fn_sigs.get_mut(&d)
    {
        sig.ret_ty = env.arena.any;
    }
}

fn record_decl_dirty_syms(ast: &AstArena, inner: DeclId, dirty: &mut SymSet) {
    match ast.decl(inner) {
        Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => {
            let _ = dirty.insert(*name);
        }
        Some(Decl::Bind { targets, .. }) => {
            for t in targets {
                if let BindTarget::Name(sym) = *t {
                    let _ = dirty.insert(sym);
                }
            }
        }
        _ => {}
    }
}

fn collect_dependent_decl_exprs(
    ast: &AstArena,
    root_decl: DeclId,
    syms: &SymSet,
) -> Option<FastHashSet<ExprId>> {
    let mut work: Vec<(ExprId, Option<DefId>)> = Vec::new();
    let mut seen: FastHashSet<ExprId> = FastHashSet::default();
    let mut matched = false;
    push_decl_exprs(ast, root_decl, None, &mut work);
    while let Some((eid, owner)) = work.pop() {
        seen.insert(eid);
        if let Some(
            Expr::Name(sym)
            | Expr::MethodCall { method: sym, .. }
            | Expr::MutMethodCall { method: sym, .. },
        ) = ast.expr(eid)
            && syms.contains(*sym)
        {
            matched = true;
        }
        push_expr_children_with_owner(ast, eid, owner, &mut work);
    }
    matched.then_some(seen)
}

fn prune_diags_in_span(diags: &mut DiagBag, outer: Span) {
    let kept: Vec<_> = diags
        .as_slice()
        .iter()
        .filter(|d| {
            !d.primary_span().is_some_and(|s| {
                s.file == outer.file && s.start >= outer.start && s.end <= outer.end
            })
        })
        .cloned()
        .collect();
    let mut next = DiagBag::new();
    next.extend_docs(kept);
    *diags = next;
}
