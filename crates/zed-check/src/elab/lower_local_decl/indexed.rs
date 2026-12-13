//! Block-local `Decl::IndexedDef` lowering for [`ZirLowerer`].
//!
//! Lowers 1D and multi-dimensional indexed definitions (point equations,
//! `lo..<hi` / `lo..=hi` ranges, explicit `with` boundaries, and piecewise
//! extensions) into canonical `Map` construction via RVSDG `Theta` loops.

#[path = "indexed_sched.rs"]
mod indexed_sched;

use zed_intern::SymId;
use zed_num::Int;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{
    BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, RangeKind, Stmt, StmtId,
};
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionKind, ValueId, ZirType};

pub(super) use self::indexed_sched::derive_indexed_axis_schedule;
use super::indexed_dense::try_lower_zir_dense_indexed_def;
use super::indexed_dense_plan::widen_axis_step_fact;
use super::indexed_dense_scan::attach_fallback_wavefront_plan;
use crate::elab::ElabError;
use crate::elab::lower_expr::lower_expr_iter;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen::unpacked::int_const_fact;
use crate::elab::reach_walk::push_indexed_def_exprs;
use crate::gen_check::IndexedDefKey;
use crate::gen_check::boundary::hyperplane::SignedAxisStep;

struct ZirIndexedCtx<'a> {
    def_id: DefId,
    prior_def: Option<DefId>,
    name: SymId,
    map_fact: &'a EdgeFact,
}

/// Lowers a block-local `Decl::IndexedDef` or `Stmt::IndexedDef` inside [`ZirLowerer`]
/// and binds its family [`DefId`] to the materialized family value.
#[expect(
    clippy::too_many_arguments,
    reason = "local indexed-def lowering threads plan key, def_id, family name, AST parts, and span"
)]
pub(super) fn lower_zir_local_indexed_def(
    ctx: &mut ZirLowerer<'_>,
    plan_key: IndexedDefKey,
    def_id: DefId,
    name: SymId,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    span: Span,
) -> Result<(), ElabError> {
    if keys.is_empty() {
        return Err(ElabError::UnsupportedExpr {
            kind: "empty indexed definition",
            span,
        });
    }
    let map_fact = ctx.def_fact(def_id);
    if !has_prior_same_scope_family(ctx, def_id, name)
        && try_lower_zir_dense_indexed_def(
            ctx, plan_key, def_id, name, keys, value, boundaries, &map_fact, span,
        )?
    {
        return Ok(());
    }
    let (prior_def, mut acc) = existing_zir_family_map(ctx, def_id, name, &map_fact, span);
    let ic = ZirIndexedCtx {
        def_id,
        prior_def,
        name,
        map_fact: &map_fact,
    };

    for b in boundaries {
        acc = lower_zir_indexed_clause(ctx, &ic, &b.keys, b.value, acc, b.span)?;
    }
    acc = lower_zir_indexed_clause(ctx, &ic, keys, value, acc, span)?;
    if let Some(pdef) = prior_def
        && pdef != def_id
    {
        ctx.bind_local(pdef, None, acc);
    }
    ctx.bind_local(def_id, Some(name), acc);
    attach_fallback_wavefront_plan(ctx, plan_key, name, map_fact.ty, span);
    Ok(())
}

fn has_prior_same_scope_family(ctx: &ZirLowerer<'_>, def_id: DefId, name: SymId) -> bool {
    let cur_scope = ctx.resolved.def(def_id).map(|info| info.scope);
    cur_scope.is_some()
        && ctx.scope_syms.get(&name).is_some_and(|&prior| {
            ctx.resolved.def(prior).map(|info| info.scope) == cur_scope
                && ctx.def_values.contains_key(&prior)
        })
}

fn existing_zir_family_map(
    ctx: &mut ZirLowerer<'_>,
    def_id: DefId,
    name: SymId,
    map_fact: &EdgeFact,
    span: Span,
) -> (Option<DefId>, ValueId) {
    let cur_scope = ctx.resolved.def(def_id).map(|info| info.scope);
    if let Some(&prior_def) = ctx.scope_syms.get(&name)
        && cur_scope.is_some()
        && ctx.resolved.def(prior_def).map(|info| info.scope) == cur_scope
        && let Some(&prior_val) = ctx.def_values.get(&prior_def)
    {
        let root_def = first_scope_def(ctx.resolved, cur_scope, name).unwrap_or(prior_def);
        return (Some(root_def), prior_val);
    }
    let empty = ctx.emit_prim(ctx.cur_region, PrimOp::MapMake, &[], map_fact.clone(), span);
    (None, empty)
}

pub(super) fn first_scope_def(
    resolved: &zed_resolve::ResolvedUnit,
    scope: Option<zed_resolve::ScopeId>,
    name: SymId,
) -> Option<DefId> {
    let sc = resolved.scope(scope?)?;
    sc.defs
        .iter()
        .copied()
        .find(|&d| resolved.def(d).is_some_and(|info| info.name == name))
}

fn lower_zir_indexed_clause(
    ctx: &mut ZirLowerer<'_>,
    ic: &ZirIndexedCtx<'_>,
    keys: &[IndexKey],
    value: ExprId,
    acc: ValueId,
    span: Span,
) -> Result<ValueId, ElabError> {
    let schedule =
        derive_indexed_axis_schedule(ctx.ast, ctx.interner, ctx.typed, ic.name, keys, value, span)?;
    let mut bound_key_vals = vec![ValueId(0); keys.len()];
    lower_zir_axis(
        ctx,
        ic,
        (keys, &schedule, 0, value),
        &mut bound_key_vals,
        acc,
        span,
    )
}

fn lower_zir_axis(
    ctx: &mut ZirLowerer<'_>,
    ic: &ZirIndexedCtx<'_>,
    plan: (&[IndexKey], &[SignedAxisStep], usize, ExprId),
    key_vals: &mut [ValueId],
    acc: ValueId,
    span: Span,
) -> Result<ValueId, ElabError> {
    let (keys, schedule, step_idx, value) = plan;
    if step_idx >= schedule.len() {
        let mark = ctx.mark_scope();
        if let Some(pdef) = ic.prior_def
            && pdef != ic.def_id
        {
            ctx.bind_local(pdef, None, acc);
        }
        ctx.bind_local(ic.def_id, Some(ic.name), acc);
        let rhs_val = lower_expr_iter(ctx, value)?;
        ctx.rollback_scope(mark);
        return Ok(emit_zir_nested_map_set(
            ctx,
            acc,
            key_vals,
            rhs_val,
            ic.map_fact,
            span,
        ));
    }
    let step = schedule[step_idx];
    match keys[step.axis] {
        IndexKey::Expr { expr, .. } => {
            key_vals[step.axis] = lower_expr_iter(ctx, expr)?;
            lower_zir_axis(
                ctx,
                ic,
                (keys, schedule, step_idx + 1, value),
                key_vals,
                acc,
                span,
            )
        }
        IndexKey::Bound {
            name: k_sym,
            iter,
            span: k_span,
        } => lower_zir_bound_axis(
            ctx,
            ic,
            (k_sym, iter, k_span, step),
            (keys, schedule, step_idx, value),
            key_vals,
            acc,
            span,
        ),
    }
}

fn lower_zir_bound_axis(
    ctx: &mut ZirLowerer<'_>,
    ic: &ZirIndexedCtx<'_>,
    bound: (SymId, ExprId, Span, SignedAxisStep),
    rest: (&[IndexKey], &[SignedAxisStep], usize, ExprId),
    key_vals: &mut [ValueId],
    acc: ValueId,
    span: Span,
) -> Result<ValueId, ElabError> {
    let (k_sym, iter, k_span, step) = bound;
    let (keys, schedule, step_idx, value) = rest;
    let (lo_v, hi_v) = lower_zir_range_bounds(ctx, iter, k_span)?;
    let init_check = if step.descending { hi_v } else { lo_v };
    let parent = ctx.cur_region;
    let axis_f = match ctx.binder_defs.get(&(k_sym, k_span)) {
        Some(&d) => widen_axis_step_fact(
            ctx.builder.module(),
            init_check,
            &ctx.def_fact(d),
            step.descending,
        ),
        None => EdgeFact::typed(ZirType::Int),
    };
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let enter_pred = ctx.emit_prim(parent, PrimOp::Le, &[lo_v, hi_v], bool_f.clone(), span);

    let (br_zero, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_zero, &[acc]);

    let (br_run, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let specs = [
        ParamSpec::named(k_sym, axis_f.clone()),
        ParamSpec::named(ic.name, ic.map_fact.clone()),
    ];
    let (theta_body, t_params) = ctx.create_region(RegionKind::ThetaBody, &specs);
    let (p_i, p_acc) = (t_params[0], t_params[1]);

    ctx.cur_region = theta_body;
    let mark = ctx.mark_scope();
    if let Some(&k_def) = ctx.binder_defs.get(&(k_sym, k_span)) {
        ctx.bind_local(k_def, Some(k_sym), p_i);
    }
    key_vals[step.axis] = p_i;
    let next_acc = lower_zir_axis(
        ctx,
        ic,
        (keys, schedule, step_idx + 1, value),
        key_vals,
        p_acc,
        span,
    )?;
    ctx.rollback_scope(mark);

    let one = ctx.emit_const(
        theta_body,
        ConstVal::Int(Int::from(1)),
        int_const_fact(1),
        span,
    );
    let (init_i, step_op, cond_op, bound_v) = if step.descending {
        (hi_v, PrimOp::Sub, PrimOp::Ge, lo_v)
    } else {
        (lo_v, PrimOp::Add, PrimOp::Le, hi_v)
    };
    let next_i = ctx.emit_prim(theta_body, step_op, &[p_i, one], axis_f.clone(), span);
    let cont = ctx.emit_prim(theta_body, cond_op, &[next_i, bound_v], bool_f, span);
    ctx.set_region_results(theta_body, &[cont, next_i, next_acc]);

    let out_facts = [axis_f, ic.map_fact.clone()];
    let th_res = ctx
        .builder
        .emit_theta(br_run, theta_body, &[init_i, acc], &out_facts, span);
    let touts = ctx.try_zir(th_res, (zed_zir::NodeId(0), Vec::new())).1;
    let final_acc = touts.get(1).copied().unwrap_or(acc);
    ctx.set_region_results(br_run, &[final_acc]);

    ctx.cur_region = parent;
    Ok(ctx.emit_gamma(
        parent,
        enter_pred,
        &[],
        &[br_zero, br_run],
        ic.map_fact,
        span,
    ))
}

pub(super) fn lower_zir_range_bounds(
    ctx: &mut ZirLowerer<'_>,
    iter: ExprId,
    span: Span,
) -> Result<(ValueId, ValueId), ElabError> {
    let Some(Expr::Range { start, kind, end }) = ctx.ast.expr(iter) else {
        return Err(ElabError::UnsupportedExpr {
            kind: "non-range indexed definition key domain",
            span,
        });
    };
    let Some(end_e) = *end else {
        return Err(ElabError::UnsupportedExpr {
            kind: "open range indexed definition key domain",
            span,
        });
    };
    let lo_v = lower_expr_iter(ctx, *start)?;
    let raw_hi = lower_expr_iter(ctx, end_e)?;
    let hi_v = match kind {
        RangeKind::Through | RangeKind::Open => raw_hi,
        RangeKind::Below => {
            let one = ctx.emit_const(
                ctx.cur_region,
                ConstVal::Int(Int::from(1)),
                int_const_fact(1),
                span,
            );
            let sub_f = ctx.expr_fact(end_e);
            ctx.emit_prim(ctx.cur_region, PrimOp::Sub, &[raw_hi, one], sub_f, span)
        }
    };
    Ok((lo_v, hi_v))
}

fn emit_zir_nested_map_set(
    ctx: &mut ZirLowerer<'_>,
    root_map: ValueId,
    keys: &[ValueId],
    val: ValueId,
    map_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    if keys.len() == 1 {
        return ctx.emit_prim(
            ctx.cur_region,
            PrimOp::MapSet,
            &[root_map, keys[0], val],
            map_fact.clone(),
            span,
        );
    }
    let reg = ctx.cur_region;
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let inner_fact = EdgeFact::unknown();
    let mut maps = Vec::with_capacity(keys.len());
    maps.push(root_map);
    for &k in &keys[..keys.len() - 1] {
        let cur = *maps.last().unwrap_or(&root_map);
        let has = ctx.emit_prim(reg, PrimOp::MapContains, &[cur, k], bool_f.clone(), span);
        let (br_empty, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let empty = ctx.emit_prim(br_empty, PrimOp::MapMake, &[], inner_fact.clone(), span);
        ctx.set_region_results(br_empty, &[empty]);
        let (br_has, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let got = ctx.emit_prim(br_has, PrimOp::MapGet, &[cur, k], inner_fact.clone(), span);
        ctx.set_region_results(br_has, &[got]);
        let sub = ctx.emit_gamma(reg, has, &[], &[br_empty, br_has], &inner_fact, span);
        maps.push(sub);
    }
    let mut updated = val;
    for level in (0..keys.len()).rev() {
        let fact = if level == 0 {
            map_fact.clone()
        } else {
            inner_fact.clone()
        };
        updated = ctx.emit_prim(
            reg,
            PrimOp::MapSet,
            &[maps[level], keys[level], updated],
            fact,
            span,
        );
    }
    updated
}

/// Extracts `(keys, value, boundaries)` from a `Stmt::IndexedDef` or unwrapped `Decl::IndexedDef`.
pub(super) fn extract_indexed_stmt_parts(
    ast: &zed_syntax::ast::AstArena,
    decl_id: Option<DeclId>,
    stmt_id: StmtId,
) -> Option<(Vec<IndexKey>, ExprId, Vec<BoundaryItem>)> {
    if let Some(did) = decl_id {
        match ast.decl(did) {
            Some(Decl::IndexedDef {
                keys,
                value,
                boundaries,
                ..
            }) => Some((keys.clone(), *value, boundaries.clone())),
            _ => None,
        }
    } else {
        match ast.stmt(stmt_id) {
            Some(Stmt::IndexedDef {
                keys,
                value,
                boundaries,
                ..
            }) => Some((keys.clone(), *value, boundaries.clone())),
            _ => None,
        }
    }
}

/// Pushes all key, value, and boundary expressions of a loop-local `IndexedDef` onto `out`.
pub(crate) fn push_indexed_stmt_exprs(
    ast: &zed_syntax::ast::AstArena,
    decl_id: Option<DeclId>,
    stmt_id: StmtId,
    out: &mut Vec<ExprId>,
) {
    if let Some(did) = decl_id {
        if let Some(Decl::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) = ast.decl(did)
        {
            push_indexed_def_exprs(keys, *value, boundaries, out);
        }
    } else if let Some(Stmt::IndexedDef {
        keys,
        value,
        boundaries,
        ..
    }) = ast.stmt(stmt_id)
    {
        push_indexed_def_exprs(keys, *value, boundaries, out);
    }
}

/// Lowers a loop-body `Stmt::IndexedDef` or `Decl::IndexedDef` in `ZirLowerer`
/// and returns its bound [`ValueId`].
pub(crate) fn exec_zir_loop_indexed_def(
    ctx: &mut ZirLowerer<'_>,
    decl_id: Option<DeclId>,
    stmt_id: StmtId,
    name: SymId,
    span: Span,
) -> Result<ValueId, ElabError> {
    let Some((keys, value, boundaries)) = extract_indexed_stmt_parts(ctx.ast, decl_id, stmt_id)
    else {
        return Err(ElabError::UnsupportedExpr {
            kind: "missing indexed definition statement",
            span,
        });
    };
    let key = decl_id.map_or(IndexedDefKey::Stmt(stmt_id), IndexedDefKey::Decl);
    let def_id = decl_id
        .and_then(|d| ctx.resolved.decl_def(d))
        .or_else(|| ctx.binder_defs.get(&(name, span)).copied())
        .ok_or(ElabError::UnresolvedBinding { name, span })?;
    lower_zir_local_indexed_def(ctx, key, def_id, name, &keys, value, &boundaries, span)?;
    ctx.def_values
        .get(&def_id)
        .copied()
        .ok_or(ElabError::UnresolvedBinding { name, span })
}
