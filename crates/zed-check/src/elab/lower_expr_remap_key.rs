//! Key/value lambda construction, minimal outer capture threading, and
//! short-tuple empty-level prefix dispatch for surface `Expr::Remap` ZIR lowering.

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{ExprId, RemapClause};
use zed_zir::{ConstVal, EdgeFact, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_closure::{CaptureInputs, compute_exprs_captures_typed};
use crate::elab::lower_expr::lower_expr_iter;
use crate::elab::lower_expr_remap::{
    expr_binder_dep, params_kp_zir_type, prefix_len_for_depth, restore_remap_lambda,
    swap_remap_env, synthetic_binder_params,
};
use crate::elab::lower_expr_step::{SavedLambdaEnv, ZirLowerer};
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::remap_expr::CheckedRemapExpr;

pub(crate) enum OutKeySpec {
    Expr(ExprId),
    InputCoord(usize),
}

pub(crate) fn build_key_lambda(
    ctx: &mut ZirLowerer<'_>,
    r: &RemapClause,
    plan: &CheckedRemapExpr,
    in_facts: (&[ZirType], &EdgeFact),
    eff_keys: &[OutKeySpec],
    shape: (usize, usize, bool),
    span: Span,
) -> Result<ValueId, ElabError> {
    let (in_key_zir, in_val_fact) = in_facts;
    let (in_depth, out_depth, is_flat_tuple_out) = shape;
    let key_val_fact = nested_key_val_fact(in_val_fact, in_depth);
    let key_exprs: Vec<ExprId> = r.out_keys.iter().map(|lv| lv.expr).collect();
    let (lam_rid, params, cap_vids, saved) = enter_remap_lambda(
        ctx,
        r,
        plan,
        in_key_zir,
        &key_val_fact,
        &key_exprs,
        in_depth,
    );
    let (kp_param, val_param) = (params[0], params[1]);
    let res_val = if in_depth == 1 {
        bind_in_depth_1(ctx, lam_rid, r, plan, kp_param, val_param, in_key_zir, span);
        emit_out_keys_value(
            ctx,
            lam_rid,
            eff_keys,
            plan,
            kp_param,
            in_key_zir,
            out_depth,
            is_flat_tuple_out,
            span,
        )?
    } else {
        emit_nested_key_body(
            ctx,
            lam_rid,
            r,
            plan,
            (kp_param, val_param),
            in_key_zir,
            eff_keys,
            (in_depth, out_depth, is_flat_tuple_out),
            span,
        )?
    };
    ctx.set_region_results(lam_rid, &[res_val]);
    let kp_ty = params_kp_zir_type(in_key_zir, in_depth, plan.input_is_flat_tuple);
    let res_ty = if in_depth >= 2 || out_depth != 1 || is_flat_tuple_out {
        ZirType::Unknown
    } else {
        lower_type_to_edge_fact(&ctx.typed.arena, plan.out_key_tys[0]).ty
    };
    let parent = restore_remap_lambda(ctx, saved);
    let fn_ty = ZirType::Function {
        params: vec![kp_ty, key_val_fact.ty],
        results: vec![res_ty],
    };
    Ok(ctx.emit_lambda(
        parent,
        lam_rid,
        2,
        1,
        &cap_vids,
        EdgeFact::typed(fn_ty),
        span,
    ))
}

pub(crate) fn build_val_lambda(
    ctx: &mut ZirLowerer<'_>,
    r: &RemapClause,
    plan: &CheckedRemapExpr,
    facts: (&[ZirType], &EdgeFact, &EdgeFact),
    in_depth: usize,
    span: Span,
) -> Result<ValueId, ElabError> {
    let (in_key_zir, in_val_fact, leaf_fact) = facts;
    let (lam_rid, params, cap_vids, saved) = enter_remap_lambda(
        ctx,
        r,
        plan,
        in_key_zir,
        in_val_fact,
        &[r.out_val],
        in_depth,
    );
    let (kp_param, val_param) = (params[0], params[1]);
    if in_depth == 1 {
        bind_in_depth_1(ctx, lam_rid, r, plan, kp_param, val_param, in_key_zir, span);
    } else {
        bind_in_prefix(
            ctx,
            lam_rid,
            r,
            plan,
            kp_param,
            Some(val_param),
            in_key_zir,
            in_depth,
            span,
        );
    }
    let res_val = lower_expr_iter(ctx, r.out_val)?;
    ctx.set_region_results(lam_rid, &[res_val]);
    let kp_ty = params_kp_zir_type(in_key_zir, in_depth, plan.input_is_flat_tuple);
    let parent = restore_remap_lambda(ctx, saved);
    let fn_ty = ZirType::Function {
        params: vec![kp_ty, in_val_fact.ty.clone()],
        results: vec![leaf_fact.ty.clone()],
    };
    Ok(ctx.emit_lambda(
        parent,
        lam_rid,
        2,
        1,
        &cap_vids,
        EdgeFact::typed(fn_ty),
        span,
    ))
}

fn enter_remap_lambda(
    ctx: &mut ZirLowerer<'_>,
    r: &RemapClause,
    plan: &CheckedRemapExpr,
    in_key_zir: &[ZirType],
    in_val_fact: &EdgeFact,
    bodies: &[ExprId],
    in_depth: usize,
) -> (RegionId, Vec<ValueId>, Vec<ValueId>, SavedLambdaEnv) {
    let binder_params = synthetic_binder_params(r);
    let cap_inputs = CaptureInputs {
        ast: ctx.ast,
        resolved: ctx.resolved,
        binder_defs: &ctx.binder_defs,
        outer_locals: &ctx.def_values,
        outer_scope_syms: &ctx.scope_syms,
        has_this: ctx.this_val.is_some(),
    };
    let captures = compute_exprs_captures_typed(
        &cap_inputs,
        Some(ctx.typed),
        &binder_params,
        bodies,
        &mut ctx.capture_scratch,
    );
    let kp_fact = EdgeFact::typed(params_kp_zir_type(
        in_key_zir,
        in_depth,
        plan.input_is_flat_tuple,
    ));
    let mut specs = vec![ParamSpec::new(kp_fact), ParamSpec::new(in_val_fact.clone())];
    let mut cap_vids =
        Vec::with_capacity(captures.free_defs.len() + usize::from(captures.captures_this));
    if captures.captures_this
        && let Some(tv) = ctx.this_val
    {
        let tf = ctx
            .builder
            .module()
            .edge_fact(tv)
            .cloned()
            .unwrap_or_else(EdgeFact::unknown);
        cap_vids.push(tv);
        specs.push(ParamSpec::new(tf));
    }
    for &def_id in &captures.free_defs {
        if let Some(&ov) = ctx.def_values.get(&def_id) {
            let of = ctx
                .builder
                .module()
                .edge_fact(ov)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            cap_vids.push(ov);
            specs.push(ParamSpec {
                name: ctx.resolved.def(def_id).map(|info| info.name),
                fact: of,
            });
        }
    }
    let (lam_rid, body_params) = ctx.create_region(RegionKind::Lambda, &specs);
    let saved = swap_remap_env(ctx, lam_rid, &body_params[2..], &captures);
    (lam_rid, body_params, cap_vids, saved)
}

#[expect(
    clippy::too_many_arguments,
    reason = "binding single-level key/value parameters threads lowerer, region, clause, plan, params, key types, and span"
)]
fn bind_in_depth_1(
    ctx: &mut ZirLowerer<'_>,
    rid: RegionId,
    r: &RemapClause,
    plan: &CheckedRemapExpr,
    kp_param: ValueId,
    val_param: ValueId,
    in_key_zir: &[ZirType],
    span: Span,
) {
    if plan.input_is_flat_tuple {
        bind_in_prefix(
            ctx,
            rid,
            r,
            plan,
            kp_param,
            Some(val_param),
            in_key_zir,
            r.key_binders.len(),
            span,
        );
    } else {
        if let Some(Some(def_id)) = plan.key_defs.first() {
            ctx.bind_local(*def_id, r.key_binders[0].name, kp_param);
        }
        if let Some(vdef) = plan.val_def {
            ctx.bind_local(vdef, r.val_binder.name, val_param);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "binding prefix tuple keys threads lowerer, region, clause, plan, kp, optional val, key types, prefix count, and span"
)]
fn bind_in_prefix(
    ctx: &mut ZirLowerer<'_>,
    rid: RegionId,
    r: &RemapClause,
    plan: &CheckedRemapExpr,
    kp_param: ValueId,
    val_param: Option<ValueId>,
    in_key_zir: &[ZirType],
    count: usize,
    span: Span,
) {
    for (i, kb) in r.key_binders.iter().enumerate().take(count) {
        if let Some(Some(def_id)) = plan.key_defs.get(i) {
            let kty = in_key_zir.get(i).cloned().unwrap_or(ZirType::Unknown);
            let kv = ctx.emit_prim(
                rid,
                PrimOp::TupleGet(u32::try_from(i).unwrap_or(u32::MAX)),
                &[kp_param],
                EdgeFact::typed(kty),
                span,
            );
            ctx.bind_local(*def_id, kb.name, kv);
        }
    }
    if let (Some(vp), Some(vdef)) = (val_param, plan.val_def) {
        ctx.bind_local(vdef, r.val_binder.name, vp);
    }
}

fn nested_key_val_fact(in_val_fact: &EdgeFact, in_depth: usize) -> EdgeFact {
    if in_depth < 2 || matches!(in_val_fact.ty, ZirType::Unknown | ZirType::Unit) {
        return in_val_fact.clone();
    }
    EdgeFact::typed(ZirType::Union(vec![in_val_fact.ty.clone(), ZirType::Unit]))
}

#[expect(
    clippy::too_many_arguments,
    reason = "nested key body builds prefix-guarded Gamma chain over in_depth levels"
)]
fn emit_nested_key_body(
    ctx: &mut ZirLowerer<'_>,
    root_rid: RegionId,
    r: &RemapClause,
    plan: &CheckedRemapExpr,
    params: (ValueId, ValueId),
    in_key_zir: &[ZirType],
    eff_keys: &[OutKeySpec],
    shape: (usize, usize, bool),
    span: Span,
) -> Result<ValueId, ElabError> {
    let int_fact = EdgeFact::typed(ZirType::Int);
    let bool_fact = EdgeFact::typed(ZirType::Bool);
    let plen = ctx.emit_prim(
        root_rid,
        PrimOp::ArrayLen,
        &[params.0],
        int_fact.clone(),
        span,
    );
    let deps: Vec<(Option<usize>, bool)> = eff_keys
        .iter()
        .map(|k| match *k {
            OutKeySpec::Expr(eid) => {
                expr_binder_dep(ctx.ast, ctx.resolved, eid, &plan.key_defs, plan.val_def)
            }
            OutKeySpec::InputCoord(idx) => (Some(idx), false),
        })
        .collect();
    let mut cur_rid = root_rid;
    let mut frames: Vec<(RegionId, ValueId, RegionId, RegionId)> = Vec::new();
    for d in (1..=shape.0).rev() {
        let d_c = ctx.emit_const(
            cur_rid,
            ConstVal::Int(Int::from(d as i64)),
            int_fact.clone(),
            span,
        );
        let cond = ctx.emit_prim(cur_rid, PrimOp::Eq, &[plen, d_c], bool_fact.clone(), span);
        let then_rid = emit_nested_depth_branch(
            ctx, d, r, plan, params, in_key_zir, eff_keys, &deps, shape, span,
        )?;
        let (else_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        frames.push((cur_rid, cond, else_rid, then_rid));
        cur_rid = else_rid;
    }
    let fb = ctx.emit_const(cur_rid, ConstVal::Unit, EdgeFact::unknown(), span);
    ctx.set_region_results(cur_rid, &[fb]);
    let mut acc = fb;
    while let Some((parent, cond, else_rid, then_rid)) = frames.pop() {
        ctx.cur_region = parent;
        acc = ctx.emit_gamma(
            parent,
            cond,
            &[],
            &[else_rid, then_rid],
            &EdgeFact::unknown(),
            span,
        );
        if !frames.is_empty() {
            ctx.set_region_results(parent, &[acc]);
        }
    }
    ctx.cur_region = root_rid;
    Ok(acc)
}

#[expect(
    clippy::too_many_arguments,
    reason = "single depth-match branch binds prefix keys and emits full or short-tuple output"
)]
fn emit_nested_depth_branch(
    ctx: &mut ZirLowerer<'_>,
    d: usize,
    r: &RemapClause,
    plan: &CheckedRemapExpr,
    params: (ValueId, ValueId),
    in_key_zir: &[ZirType],
    eff_keys: &[OutKeySpec],
    deps: &[(Option<usize>, bool)],
    shape: (usize, usize, bool),
    span: Span,
) -> Result<RegionId, ElabError> {
    let (kp_param, val_param) = params;
    let (in_depth, out_depth, is_flat_tuple_out) = shape;
    let (then_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let mark = ctx.mark_scope();
    ctx.cur_region = then_rid;
    let then_val = if d == in_depth {
        bind_in_prefix(
            ctx,
            then_rid,
            r,
            plan,
            kp_param,
            Some(val_param),
            in_key_zir,
            in_depth,
            span,
        );
        emit_out_keys_value(
            ctx,
            then_rid,
            eff_keys,
            plan,
            kp_param,
            in_key_zir,
            out_depth,
            is_flat_tuple_out,
            span,
        )?
    } else {
        let keep = prefix_len_for_depth(deps, d);
        if keep == 0 || keep >= out_depth || is_flat_tuple_out {
            ctx.emit_const(then_rid, ConstVal::Unit, EdgeFact::unknown(), span)
        } else {
            bind_in_prefix(ctx, then_rid, r, plan, kp_param, None, in_key_zir, d, span);
            emit_out_keys_value(
                ctx,
                then_rid,
                &eff_keys[..keep],
                plan,
                kp_param,
                in_key_zir,
                out_depth,
                false,
                span,
            )?
        }
    };
    ctx.set_region_results(then_rid, &[then_val]);
    ctx.rollback_scope(mark);
    Ok(then_rid)
}

#[expect(
    clippy::too_many_arguments,
    reason = "output key tuple emission threads lowerer, region, key specs, plan, kp, key types, depth, tuple flag, and span"
)]
fn emit_out_keys_value(
    ctx: &mut ZirLowerer<'_>,
    rid: RegionId,
    keys: &[OutKeySpec],
    plan: &CheckedRemapExpr,
    kp_param: ValueId,
    in_key_zir: &[ZirType],
    out_depth: usize,
    is_flat_tuple_out: bool,
    span: Span,
) -> Result<ValueId, ElabError> {
    ctx.cur_region = rid;
    let mut vals = Vec::with_capacity(keys.len());
    for k in keys {
        let v = match *k {
            OutKeySpec::Expr(eid) => lower_expr_iter(ctx, eid)?,
            OutKeySpec::InputCoord(idx) => {
                if let Some(Some(def_id)) = plan.key_defs.get(idx)
                    && let Some(&bound) = ctx.def_values.get(def_id)
                {
                    bound
                } else if in_key_zir.len() == 1 && !plan.input_is_flat_tuple {
                    kp_param
                } else {
                    let kty = in_key_zir.get(idx).cloned().unwrap_or(ZirType::Unknown);
                    ctx.emit_prim(
                        rid,
                        PrimOp::TupleGet(u32::try_from(idx).unwrap_or(u32::MAX)),
                        &[kp_param],
                        EdgeFact::typed(kty),
                        span,
                    )
                }
            }
        };
        vals.push(v);
    }
    if out_depth == 1 && !is_flat_tuple_out {
        return Ok(vals.into_iter().next().unwrap_or(ValueId(0)));
    }
    Ok(ctx.emit_prim(rid, PrimOp::TupleMake, &vals, EdgeFact::unknown(), span))
}
