//! Short-circuit `Gamma`, `if`/`else`, and minimal-capture `Lambda` lowering
//! steps for [`ZirLowerer`].

use zed_hash::FastHashMap;
use zed_span::Span;
use zed_syntax::ast::{ExprId, Param};
use zed_zir::{ConstVal, EdgeFact, ParamSpec, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::block_elab::stdio_push as sp;
use crate::elab::block_plan::BranchSpec;
use crate::elab::lower_closure::{CaptureInputs, CaptureSet, compute_lambda_captures_for_expr};
use crate::elab::lower_expr_else::step_else_or_match;
use crate::elab::lower_expr_step::{LowerStep, SavedLambdaEnv, ScopeMark, ZirLowerer, pop_val};
use crate::elab::lower_ty::lower_type_to_edge_fact;

pub(crate) fn exec_return_stmt(
    ctx: &mut ZirLowerer<'_>,
    exprs: &[ExprId],
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    if ctx.non_tail_depth > 0 {
        return Err(ElabError::UnsupportedExpr {
            kind: "non-tail return inside value expression",
            span,
        });
    }
    let fact = match exprs {
        [] => EdgeFact::typed(ZirType::Unit),
        [only] => ctx.expr_fact(*only),
        many => EdgeFact::typed(ZirType::Tuple(
            many.iter().map(|&e| ctx.expr_fact(e).ty).collect(),
        )),
    };
    work.extend([
        LowerStep::FinishReturnStmt {
            count: exprs.len(),
            fact,
            span,
        },
        LowerStep::PopNonTail,
    ]);
    ctx.non_tail_depth += 1;
    work.extend(exprs.iter().rev().copied().map(LowerStep::EnterExpr));
    Ok(())
}

pub(crate) fn step_control_flow(
    ctx: &mut ZirLowerer<'_>,
    step: LowerStep,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match step {
        LowerStep::AfterShortCircuitLhs {
            is_and,
            rhs,
            fact,
            span,
        } => after_short_circuit_lhs(ctx, is_and, rhs, fact, span, work, vals),
        LowerStep::FinishShortCircuitBranch {
            parent,
            branch_rid,
            mark,
            is_and,
            lhs_val,
            fact,
            span,
        } => finish_short_circuit_branch(
            ctx, parent, branch_rid, mark, is_and, lhs_val, fact, span, vals,
        ),
        LowerStep::AfterIfCond {
            then_br,
            else_br,
            fact,
            span,
        } => after_if_cond(ctx, then_br, else_br, fact, span, work, vals),
        LowerStep::AfterIfThen {
            parent,
            cond_val,
            then_rid,
            then_mark,
            else_br,
            fact,
            span,
        } => after_if_then(
            ctx, parent, cond_val, then_rid, then_mark, else_br, fact, span, work, vals,
        ),
        LowerStep::FinishIfElse {
            parent,
            cond_val,
            then_rid,
            else_rid,
            else_mark,
            fact,
            span,
        } => finish_if_else(
            ctx, parent, cond_val, then_rid, else_rid, else_mark, fact, span, vals,
        ),
        LowerStep::EnterLambda {
            id,
            params,
            body,
            fn_fact,
            span,
        } => enter_lambda(ctx, id, &params, body, fn_fact, span, work),
        LowerStep::FinishLambda {
            saved,
            body_rid,
            param_count,
            captures,
            fn_fact,
            span,
        } => finish_lambda(
            ctx,
            saved,
            body_rid,
            param_count,
            &captures,
            fn_fact,
            span,
            vals,
        ),
        other => step_else_or_match(ctx, other, work, vals),
    }
}

fn after_short_circuit_lhs(
    ctx: &mut ZirLowerer<'_>,
    is_and: bool,
    rhs: ExprId,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let lhs_val = pop_val(vals);
    let parent = ctx.cur_region;
    for p in sp::collect_stdio_push_ports(ctx, &[rhs]) {
        let _ = sp::ensure_zir_port_state(ctx, parent, p, span);
    }
    let mark = ctx.mark_scope();
    let (branch_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    sp::inherit_parent_port_states(ctx, parent, branch_rid);
    ctx.cur_region = branch_rid;
    work.push(LowerStep::FinishShortCircuitBranch {
        parent,
        branch_rid,
        mark,
        is_and,
        lhs_val,
        fact,
        span,
    });
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    work.push(LowerStep::EnterExpr(rhs));
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "short-circuit Gamma finalization requires parent, rhs branch, scope mark, op, lhs, fact, span, and stack"
)]
fn finish_short_circuit_branch(
    ctx: &mut ZirLowerer<'_>,
    parent: RegionId,
    branch_rid: RegionId,
    mark: ScopeMark,
    is_and: bool,
    lhs_val: ValueId,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let rhs_val = pop_val(vals);
    ctx.set_region_results(branch_rid, &[rhs_val]);
    ctx.rollback_scope(mark);
    let (short_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    sp::inherit_parent_port_states(ctx, parent, short_rid);
    let b_fact = EdgeFact::typed(ZirType::Bool);
    let short_const = ctx.emit_const(short_rid, ConstVal::Bool(!is_and), b_fact, span);
    ctx.set_region_results(short_rid, &[short_const]);
    ctx.cur_region = parent;
    let (e_rid, t_rid) = if is_and {
        (short_rid, branch_rid)
    } else {
        (branch_rid, short_rid)
    };
    vals.push(sp::emit_if_gamma_with_ports(
        ctx, parent, lhs_val, e_rid, t_rid, &fact, span,
    ));
    Ok(())
}

fn push_branch_spec(
    ctx: &mut ZirLowerer<'_>,
    spec: BranchSpec,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) {
    match spec {
        BranchSpec::Expr(eid) => work.push(LowerStep::EnterExpr(eid)),
        BranchSpec::Seq {
            stmts,
            tail,
            prefix_discard,
            span: bspan,
        } => work.push(LowerStep::EnterBlock {
            stmts,
            tail,
            prefix_discard,
            fact,
            span: bspan,
        }),
        BranchSpec::Unit => {
            let unit_v = ctx.emit_const(
                ctx.cur_region,
                ConstVal::Unit,
                EdgeFact::typed(ZirType::Unit),
                span,
            );
            vals.push(unit_v);
        }
    }
}

fn after_if_cond(
    ctx: &mut ZirLowerer<'_>,
    then_br: BranchSpec,
    else_br: BranchSpec,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let cond_val = pop_val(vals);
    let parent = ctx.cur_region;
    crate::elab::lower_intrinsic::seed_if_branch_ports(ctx, parent, &then_br, &else_br, span);
    let then_mark = ctx.mark_scope();
    let (then_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    sp::inherit_parent_port_states(ctx, parent, then_rid);
    ctx.cur_region = then_rid;
    work.push(LowerStep::AfterIfThen {
        parent,
        cond_val,
        then_rid,
        then_mark,
        else_br,
        fact: fact.clone(),
        span,
    });
    push_branch_spec(ctx, then_br, fact, span, work, vals);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "if-then continuation bridges parent, cond, then region, mark, else branch, fact, and stacks"
)]
fn after_if_then(
    ctx: &mut ZirLowerer<'_>,
    parent: RegionId,
    cond_val: ValueId,
    then_rid: RegionId,
    then_mark: ScopeMark,
    else_br: BranchSpec,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let then_val = pop_val(vals);
    ctx.set_region_results(then_rid, &[then_val]);
    ctx.rollback_scope(then_mark);
    let else_mark = ctx.mark_scope();
    let (else_rid, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    sp::inherit_parent_port_states(ctx, parent, else_rid);
    ctx.cur_region = else_rid;
    work.push(LowerStep::FinishIfElse {
        parent,
        cond_val,
        then_rid,
        else_rid,
        else_mark,
        fact: fact.clone(),
        span,
    });
    push_branch_spec(ctx, else_br, fact, span, work, vals);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "if-else finalization emits Gamma from parent, cond, then/else regions, mark, fact, and stack"
)]
fn finish_if_else(
    ctx: &mut ZirLowerer<'_>,
    parent: RegionId,
    cond_val: ValueId,
    then_rid: RegionId,
    else_rid: RegionId,
    else_mark: ScopeMark,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let else_val = pop_val(vals);
    ctx.set_region_results(else_rid, &[else_val]);
    ctx.rollback_scope(else_mark);
    ctx.cur_region = parent;
    vals.push(sp::emit_if_gamma_with_ports(
        ctx, parent, cond_val, else_rid, then_rid, &fact, span,
    ));
    Ok(())
}

fn enter_lambda(
    ctx: &mut ZirLowerer<'_>,
    id: Option<ExprId>,
    params: &[Param],
    body: ExprId,
    fn_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let cap_inputs = CaptureInputs {
        ast: ctx.ast,
        resolved: ctx.resolved,
        binder_defs: &ctx.binder_defs,
        outer_locals: &ctx.def_values,
        outer_scope_syms: &ctx.scope_syms,
        has_this: ctx.this_val.is_some(),
    };
    let captures = compute_lambda_captures_for_expr(
        &cap_inputs,
        Some(ctx.typed),
        id,
        params,
        body,
        &mut ctx.capture_scratch,
    );
    let (specs, cap_vids) = build_lambda_specs(ctx, params, &captures);
    let (body_rid, body_params) = ctx.create_region(RegionKind::Lambda, &specs);
    let saved = swap_in_lambda_env(ctx, body_rid, &body_params, params, &captures);
    if let Some(lam_id) = id {
        crate::elab::corpus_helpers::bind_zir_lambda_param_pats(
            ctx,
            lam_id,
            params,
            &body_params,
            span,
        );
    }

    let param_count = u32::try_from(params.len()).unwrap_or(u32::MAX);
    work.push(LowerStep::FinishLambda {
        saved,
        body_rid,
        param_count,
        captures: cap_vids,
        fn_fact,
        span,
    });
    work.push(LowerStep::EnterExpr(body));
    Ok(())
}

fn build_lambda_specs(
    ctx: &ZirLowerer<'_>,
    params: &[Param],
    captures: &CaptureSet,
) -> (Vec<ParamSpec>, Vec<ValueId>) {
    let mut cap_vids =
        Vec::with_capacity(captures.free_defs.len() + usize::from(captures.captures_this));
    let mut specs = Vec::with_capacity(params.len() + cap_vids.capacity());

    for p in params {
        let p_fact = ctx
            .binder_defs
            .get(&(p.name, p.span))
            .and_then(|&d| ctx.typed.def_type(d))
            .map_or_else(EdgeFact::unknown, |t| {
                lower_type_to_edge_fact(&ctx.typed.arena, t)
            });
        specs.push(ParamSpec::named(p.name, p_fact));
    }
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
    (specs, cap_vids)
}

fn swap_in_lambda_env(
    ctx: &mut ZirLowerer<'_>,
    body_rid: RegionId,
    body_params: &[ValueId],
    params: &[Param],
    captures: &CaptureSet,
) -> SavedLambdaEnv {
    let saved = SavedLambdaEnv {
        region: ctx.cur_region,
        def_values: std::mem::take(&mut ctx.def_values),
        scope_syms: std::mem::take(&mut ctx.scope_syms),
        def_undo: std::mem::take(&mut ctx.def_undo),
        sym_undo: std::mem::take(&mut ctx.sym_undo),
        this_val: ctx.this_val.take(),
        non_tail_depth: std::mem::replace(&mut ctx.non_tail_depth, 0),
    };
    ctx.cur_region = body_rid;
    ctx.def_values = FastHashMap::default();
    ctx.def_values.reserve(body_params.len());
    for (i, p) in params.iter().enumerate() {
        if let (Some(&def_id), Some(&p_vid)) =
            (ctx.binder_defs.get(&(p.name, p.span)), body_params.get(i))
        {
            ctx.def_values.insert(def_id, p_vid);
            ctx.scope_syms.insert(p.name, def_id);
        }
    }
    let mut cap_slot = params.len();
    if captures.captures_this && cap_slot < body_params.len() {
        ctx.this_val = Some(body_params[cap_slot]);
        cap_slot += 1;
    }
    for &def_id in &captures.free_defs {
        if let Some(&cap_param_vid) = body_params.get(cap_slot) {
            ctx.def_values.insert(def_id, cap_param_vid);
            if let Some(info) = ctx.resolved.def(def_id) {
                ctx.scope_syms.insert(info.name, def_id);
            }
            cap_slot += 1;
        }
    }
    saved
}

#[expect(
    clippy::too_many_arguments,
    reason = "lambda finalization restores saved outer env and emits NodeKind::Lambda with explicit captures"
)]
fn finish_lambda(
    ctx: &mut ZirLowerer<'_>,
    saved: SavedLambdaEnv,
    body_rid: RegionId,
    param_count: u32,
    captures: &[ValueId],
    fn_fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let body_val = pop_val(vals);
    ctx.set_region_results(body_rid, &[body_val]);
    ctx.cur_region = saved.region;
    ctx.def_values = saved.def_values;
    ctx.scope_syms = saved.scope_syms;
    ctx.def_undo = saved.def_undo;
    ctx.sym_undo = saved.sym_undo;
    ctx.this_val = saved.this_val;
    ctx.non_tail_depth = saved.non_tail_depth;

    let lam_val = ctx.emit_lambda(
        ctx.cur_region,
        body_rid,
        param_count,
        1,
        captures,
        fn_fact,
        span,
    );
    vals.push(lam_val);
    Ok(())
}
