//! ZIR and `zed-kernel` lowering for Wave Q3 [`CollPartWinPlan`] operations
//! (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_kernel::{Prim, Term, TermId, Value};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::Expr;
use zed_zir::{ConstVal, EdgeFact, PrimOp, ValueId};

use crate::coll_part_win::CollPartWinPlan;
use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_r3::KR3Step;
use crate::elab::kernel_bridge_r3_ops::k_prim;
use crate::elab::kernel_bridge_step::{KStep, drain_terms};
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals};
use crate::elab::lower_r3_ops::R3Step;
use crate::elab::r3_plan_flags::extract_all_arg_sources;

/// Schedules ZIR lowering for a checked [`CollPartWinPlan`].
pub(crate) fn enter_zir_coll_part_win(
    ctx: &mut ZirLowerer<'_>,
    plan: CollPartWinPlan,
    expr: Expr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    if let Some(b) = plan.const_bool {
        let v = ctx.emit_const(ctx.cur_region, ConstVal::Bool(b), fact, span);
        vals.push(v);
        return Ok(());
    }
    let all = extract_all_arg_sources(&expr);
    let count = plan.arg_count.min(all.len());
    work.push(LowerStep::R3(Box::new(R3Step::CollPartWin {
        mode: plan.mode,
        count,
        skip_atom: plan.skip_atom,
        partition_map_tags: plan.partition_map_tags,
        fact,
        span,
    })));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in all[..count].iter().rev() {
        work.push(LowerStep::EvalArg(*src));
    }
    Ok(())
}

/// Emits `PrimOp::CollPartWin` after evaluating its runtime operands in ZIR.
#[expect(
    clippy::too_many_arguments,
    reason = "ZIR step completion unpacks CollPartWin frame fields"
)]
pub(crate) fn finish_zir_coll_part_win(
    ctx: &mut ZirLowerer<'_>,
    mode: i64,
    count: usize,
    skip_atom: Option<SymId>,
    partition_map_tags: Vec<(SymId, SymId)>,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> ValueId {
    let args = drain_vals(vals, count);
    let mode_v = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Int(Int::from(mode)),
        EdgeFact::unknown(),
        span,
    );
    let mut op_args = Vec::with_capacity(2 + args.len() + partition_map_tags.len() * 2);
    op_args.push(mode_v);
    op_args.extend(args);
    if let Some(sa) = skip_atom {
        op_args.push(ctx.emit_const(
            ctx.cur_region,
            ConstVal::Atom(sa),
            EdgeFact::unknown(),
            span,
        ));
    }
    for (tag_sym, field_sym) in partition_map_tags {
        op_args.push(ctx.emit_const(
            ctx.cur_region,
            ConstVal::Atom(tag_sym),
            EdgeFact::unknown(),
            span,
        ));
        op_args.push(ctx.emit_const(
            ctx.cur_region,
            ConstVal::Int(Int::from(i64::from(field_sym.0))),
            EdgeFact::unknown(),
            span,
        ));
    }
    ctx.emit_prim(ctx.cur_region, PrimOp::CollPartWin, &op_args, fact, span)
}

/// Schedules `zed-kernel` lowering for a checked [`CollPartWinPlan`].
pub(crate) fn enter_kernel_coll_part_win(
    ctx: &mut KernelLowerer<'_>,
    plan: CollPartWinPlan,
    expr: Expr,
    span: Span,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    if let Some(b) = plan.const_bool {
        vals.push(ctx.arena.alloc(Term::Lit(Value::Bool(b))));
        return Ok(());
    }
    let all = extract_all_arg_sources(&expr);
    let count = plan.arg_count.min(all.len());
    work.push(KStep::R3(Box::new(KR3Step::CollPartWin {
        mode: plan.mode,
        count,
        skip_atom: plan.skip_atom,
        partition_map_tags: plan.partition_map_tags,
        span,
    })));
    work.push(KStep::PopNonTail);
    for src in all[..count].iter().rev() {
        work.push(KStep::EvalArg(*src));
    }
    work.push(KStep::PushNonTail);
    Ok(())
}

/// Emits `Prim::CollPartWin` after evaluating its runtime operands in `zed-kernel`.
pub(crate) fn finish_kernel_coll_part_win(
    ctx: &mut KernelLowerer<'_>,
    mode: i64,
    count: usize,
    skip_atom: Option<SymId>,
    partition_map_tags: Vec<(SymId, SymId)>,
    span: Span,
    vals: &mut Vec<TermId>,
) -> TermId {
    let args = drain_terms(vals, count);
    let mode_t = ctx.arena.alloc(Term::Lit(Value::Int(Int::from(mode))));
    let mut op_args = Vec::with_capacity(2 + args.len() + partition_map_tags.len() * 2);
    op_args.push(mode_t);
    op_args.extend(args);
    if let Some(sa) = skip_atom {
        op_args.push(ctx.arena.alloc(Term::Lit(Value::Atom {
            name: sa,
            payload: Vec::new(),
        })));
    }
    for (tag_sym, field_sym) in partition_map_tags {
        op_args.push(ctx.arena.alloc(Term::Lit(Value::Atom {
            name: tag_sym,
            payload: Vec::new(),
        })));
        op_args.push(
            ctx.arena
                .alloc(Term::Lit(Value::Int(Int::from(i64::from(field_sym.0))))),
        );
    }
    k_prim(ctx, Prim::CollPartWin, op_args, span)
}

/// Emits `ArrayPush(acc, body_val)` or, for `for ... where match`, a conditional
/// `Gamma` that skips `#__where_match_skip` without mutating or allocating `acc`.
pub(crate) fn emit_zir_for_push_or_skip(
    ctx: &mut ZirLowerer<'_>,
    reg: zed_zir::RegionId,
    body_expr: zed_syntax::ast::ExprId,
    acc: ValueId,
    body_val: ValueId,
    acc_arr_f: EdgeFact,
    span: Span,
) -> ValueId {
    let (Some(_), Some(skip_sym)) = (
        zed_syntax::split_where_match_body(ctx.ast, ctx.interner, body_expr),
        ctx.interner.get(zed_syntax::WHERE_MATCH_SKIP_ATOM),
    ) else {
        return ctx.emit_prim(reg, PrimOp::ArrayPush, &[acc, body_val], acc_arr_f, span);
    };
    let is_skip = ctx.emit_prim(
        reg,
        PrimOp::AtomIs(skip_sym),
        &[body_val],
        EdgeFact::typed(zed_zir::ZirType::Bool),
        span,
    );
    let (br_push, _) = ctx.create_region(zed_zir::RegionKind::GammaBranch, &[]);
    let pushed = ctx.emit_prim(
        br_push,
        PrimOp::ArrayPush,
        &[acc, body_val],
        acc_arr_f.clone(),
        span,
    );
    ctx.set_region_results(br_push, &[pushed]);
    let (br_skip, _) = ctx.create_region(zed_zir::RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_skip, &[acc]);
    ctx.emit_gamma(reg, is_skip, &[], &[br_push, br_skip], &acc_arr_f, span)
}

/// Emits `ArrayPush(acc, iter_val)` or, for `for ... where match`, a conditional
/// `Term::If` that skips `#__where_match_skip` without pushing to `acc`.
pub(crate) fn emit_kernel_for_push_or_skip(
    ctx: &mut KernelLowerer<'_>,
    body_expr: zed_syntax::ast::ExprId,
    acc: TermId,
    iter_val: TermId,
    span: Span,
) -> TermId {
    let (Some(_), Some(skip_sym)) = (
        zed_syntax::split_where_match_body(ctx.ast, ctx.interner, body_expr),
        ctx.interner.get(zed_syntax::WHERE_MATCH_SKIP_ATOM),
    ) else {
        return k_prim(ctx, Prim::ArrayPush, vec![acc, iter_val], span);
    };
    let tag_lit = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::atom(skip_sym)), span);
    let is_skip = k_prim(ctx, Prim::IsAtom, vec![iter_val, tag_lit], span);
    let pushed = k_prim(ctx, Prim::ArrayPush, vec![acc, iter_val], span);
    ctx.arena.alloc_spanned(
        Term::If {
            cond: is_skip,
            then_br: acc,
            else_br: pushed,
        },
        span,
    )
}
