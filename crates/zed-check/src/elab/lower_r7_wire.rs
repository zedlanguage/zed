//! Iterative ZIR lowering for `R7-01/rt-compile`, `R7-03b/user-grammar`,
//! and `R7-03b/persist-store` (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};
use zed_zir::{ConstVal, EdgeFact, PrimOp, Purity, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals};
pub(crate) use crate::elab::lower_r7_wire_kernel::{
    KR7Step, run_r7_kernel_step, try_enter_r7_kernel_expr,
};
use crate::persist_store_wire::StoreOpKind;
use crate::rt_compile_wire::{DEFAULT_RT_COMPILE_MEM_LIMIT, DEFAULT_RT_COMPILE_WORK_LIMIT};
use crate::user_grammar_wire::{GrammarOpCall, GrammarOpKind};

/// ZIR worklist step for `R7` runtime compile, user-grammar, and store ops.
pub(crate) enum ZirR7Step {
    RtCompile {
        target_fid: i64,
        has_work: bool,
        has_mem: bool,
        static_count: usize,
        fact: EdgeFact,
        span: Span,
    },
    Grammar {
        kind: GrammarOpKind,
        rule_idx: u32,
        has_delim: bool,
        fact: EdgeFact,
        span: Span,
    },
    Store {
        kind: StoreOpKind,
        arg_count: usize,
        fact: EdgeFact,
        span: Span,
    },
}

/// Attempts to lower an `R7` expression (`compile`, grammar op, or `store_*`) into ZIR.
pub(crate) fn try_enter_r7_zir_expr(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    expr: &Expr,
    fact: &EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<bool, ElabError> {
    if let Some(plan) = ctx.typed.r7.rt_compile_sites.get(&eid).cloned() {
        let target_fid = plan
            .target_def
            .and_then(|d| ctx.func_ids.get(d).copied())
            .map_or(-1i64, |fid| i64::from(fid.0));
        work.push(LowerStep::R7(Box::new(ZirR7Step::RtCompile {
            target_fid,
            has_work: plan.work_limit_expr.is_some(),
            has_mem: plan.mem_limit_expr.is_some(),
            static_count: plan.static_args.len(),
            fact: fact.clone(),
            span,
        })));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        for &s in plan.static_args.iter().rev() {
            work.push(LowerStep::EnterExpr(s));
        }
        work.push(LowerStep::EnterExpr(plan.target_expr));
        if let Some(m) = plan.mem_limit_expr {
            work.push(LowerStep::EnterExpr(m));
        }
        if let Some(w) = plan.work_limit_expr {
            work.push(LowerStep::EnterExpr(w));
        }
        return Ok(true);
    }
    if let Some(gop) = ctx.typed.r7.grammar_ops.get(&eid).copied() {
        let (arg_exprs, has_delim) = extract_grammar_arg_exprs(expr, gop);
        work.push(LowerStep::R7(Box::new(ZirR7Step::Grammar {
            kind: gop.kind,
            rule_idx: gop.rule_idx,
            has_delim,
            fact: fact.clone(),
            span,
        })));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        for &e in arg_exprs.iter().rev() {
            work.push(LowerStep::EnterExpr(e));
        }
        return Ok(true);
    }
    if let Some(sop) = ctx.typed.r7.store_ops.get(&eid).cloned() {
        let mut impure_fact = fact.clone();
        impure_fact.purity = Purity::Impure;
        work.push(LowerStep::R7(Box::new(ZirR7Step::Store {
            kind: sop.kind,
            arg_count: sop.arg_exprs.len(),
            fact: impure_fact,
            span,
        })));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        for &e in sop.arg_exprs.iter().rev() {
            work.push(LowerStep::EnterExpr(e));
        }
        return Ok(true);
    }
    Ok(false)
}

/// Finishes one [`ZirR7Step`] on the ZIR lowering value stack.
pub(crate) fn run_r7_zir_step(
    ctx: &mut ZirLowerer<'_>,
    step: ZirR7Step,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match step {
        ZirR7Step::RtCompile {
            target_fid,
            has_work,
            has_mem,
            static_count,
            fact,
            span,
        } => finish_zir_rt_compile(
            ctx,
            (target_fid, has_work, has_mem, static_count),
            fact,
            span,
            vals,
        ),
        ZirR7Step::Grammar {
            kind,
            rule_idx,
            has_delim,
            fact,
            span,
        } => finish_zir_grammar(ctx, kind, rule_idx, has_delim, fact, span, vals),
        ZirR7Step::Store {
            kind,
            arg_count,
            fact,
            span,
        } => finish_zir_store(ctx, kind, arg_count, fact, span, vals),
    }
    Ok(())
}

fn finish_zir_rt_compile(
    ctx: &mut ZirLowerer<'_>,
    spec: (i64, bool, bool, usize),
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) {
    let (target_fid, has_work, has_mem, static_count) = spec;
    let int_f = EdgeFact::typed(ZirType::Int);
    let pop_n = usize::from(has_work) + usize::from(has_mem) + 1 + static_count;
    let mut drained = drain_vals(vals, pop_n).into_iter();
    let work_v = if has_work {
        drained.next().unwrap_or(ValueId(0))
    } else {
        ctx.emit_const(
            ctx.cur_region,
            ConstVal::Int(Int::from(DEFAULT_RT_COMPILE_WORK_LIMIT as i64)),
            int_f.clone(),
            span,
        )
    };
    let mem_v = if has_mem {
        drained.next().unwrap_or(ValueId(0))
    } else {
        ctx.emit_const(
            ctx.cur_region,
            ConstVal::Int(Int::from(DEFAULT_RT_COMPILE_MEM_LIMIT as i64)),
            int_f.clone(),
            span,
        )
    };
    let target_v = drained.next().unwrap_or(ValueId(0));
    let fid_v = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Int(Int::from(target_fid)),
        int_f,
        span,
    );
    let mut ins = Vec::with_capacity(4 + static_count);
    ins.extend([fid_v, work_v, mem_v, target_v]);
    ins.extend(drained);
    let out = ctx.emit_prim(ctx.cur_region, PrimOp::RtCompile, &ins, fact, span);
    vals.push(out);
}

fn finish_zir_grammar(
    ctx: &mut ZirLowerer<'_>,
    kind: GrammarOpKind,
    rule_idx: u32,
    has_delim: bool,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let str_f = EdgeFact::typed(ZirType::Str);
    let mut drained = drain_vals(vals, 1 + usize::from(has_delim)).into_iter();
    let input_v = drained.next().unwrap_or(ValueId(0));
    let blob_v = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Bytes(ctx.typed.r7.user_grammars.zug1_blob.clone()),
        bytes_f,
        span,
    );
    let rule_v = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Int(Int::from(i64::from(rule_idx))),
        int_f,
        span,
    );
    let out = match kind {
        GrammarOpKind::Parse => ctx.emit_prim(
            ctx.cur_region,
            PrimOp::GrammarParse,
            &[blob_v, rule_v, input_v],
            fact,
            span,
        ),
        GrammarOpKind::Serialize => ctx.emit_prim(
            ctx.cur_region,
            PrimOp::GrammarSerialize,
            &[blob_v, rule_v, input_v],
            fact,
            span,
        ),
        GrammarOpKind::ParseRecover => {
            let delim_v = if has_delim {
                drained.next().unwrap_or(ValueId(0))
            } else {
                ctx.emit_const(ctx.cur_region, ConstVal::Str("\n".to_owned()), str_f, span)
            };
            ctx.emit_prim(
                ctx.cur_region,
                PrimOp::GrammarParseRecover,
                &[blob_v, rule_v, input_v, delim_v],
                fact,
                span,
            )
        }
    };
    vals.push(out);
}

fn finish_zir_store(
    ctx: &mut ZirLowerer<'_>,
    kind: StoreOpKind,
    arg_count: usize,
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) {
    let arg_vals = drain_vals(vals, arg_count);
    let op_v = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Int(Int::from(i64::from(kind as u8))),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let sym_v = ctx.emit_const(
        ctx.cur_region,
        ConstVal::Bytes(ctx.typed.r7.store_sym_blob.clone()),
        EdgeFact::typed(ZirType::Bytes),
        span,
    );
    let mut ins = Vec::with_capacity(2 + arg_vals.len());
    ins.push(op_v);
    ins.push(sym_v);
    ins.extend(arg_vals);
    let out = ctx.emit_prim(ctx.cur_region, PrimOp::StoreOp, &ins, fact, span);
    vals.push(out);
}

pub(crate) fn extract_grammar_arg_exprs(expr: &Expr, gop: GrammarOpCall) -> (Vec<ExprId>, bool) {
    match expr {
        Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. } => (vec![*receiver], false),
        Expr::MethodCall { receiver, args, .. } => {
            if gop.is_static {
                let es: Vec<ExprId> = args.iter().filter_map(|a| a.value).collect();
                let has_delim = gop.kind == GrammarOpKind::ParseRecover && es.len() == 2;
                (es, has_delim)
            } else {
                (vec![*receiver], false)
            }
        }
        _ => (Vec::new(), false),
    }
}
