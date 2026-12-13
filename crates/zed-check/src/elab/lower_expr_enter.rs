//! Expression entry, literal emission, `is`, and statement dispatch for [`ZirLowerer`].

use zed_intern::SymId;
use zed_resolve::Resolution;
use zed_span::Span;
use zed_syntax::ast::{BinOp, CallArg, Expr, ExprId, RangeKind, Stmt, StmtId};
use zed_zir::{ConstVal, EdgeFact, ValueId, ZirType};

use crate::elab::ElabError;
use crate::elab::block_elab::destruct::push_zir_push_stmt;
use crate::elab::block_plan::BlockStmtSlice;
use crate::elab::lower_expr_call::{enter_call, enter_selected_call};
use crate::elab::lower_expr_coll::{CollStep, enter_coll_op};
use crate::elab::lower_expr_record::{enter_field_access, enter_record_lit, enter_with_expr};
use crate::elab::lower_expr_remap::try_enter_r3_wire_expr;
use crate::elab::lower_expr_step::{
    LowerStep, ZirLowerer, emit_float_lit, emit_int_lit, emit_rat_lit, emit_str_lit,
};
use crate::elab::lower_expr_with::enter_must_consume_expr;
use crate::elab::lower_local_decl::{
    exec_zir_indexed_def, exec_zir_local_decl, try_enter_dense_family_read,
};
use crate::elab::lower_overload_val::eta_wrap_func;
use crate::elab::lower_r3_ops::{enter_r3_join, enter_r3_order, enter_r3_scan};
use crate::elab::lower_remap::enter_remap_op;
use crate::elab::reach::{enter_if_expr, is_pruned_short_circuit_rhs};

pub(crate) fn enter_expr(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let expr = ctx
        .ast
        .expr(eid)
        .ok_or(ElabError::MissingAstNode {
            kind: "expr",
            id: eid.0,
        })?
        .clone();
    let span = ctx.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
    let fact = ctx.expr_fact(eid);
    match expr {
        Expr::Int(sym) => emit_int_lit(ctx, sym, fact, span, vals),
        Expr::Rat(sym) => emit_rat_lit(ctx, sym, fact, span, vals),
        Expr::Float(sym) => emit_float_lit(ctx, sym, fact, span, vals),
        Expr::String(sym) => emit_str_lit(ctx, sym, fact, span, vals),
        Expr::StringInterp { parts, .. } => {
            crate::elab::lower_interp::enter_zir_string_interp(ctx, eid, parts, fact, span, work)
        }
        Expr::Bool(b) => {
            vals.push(ctx.emit_const(ctx.cur_region, ConstVal::Bool(b), fact, span));
            Ok(())
        }
        Expr::Atom(sym) => {
            vals.push(ctx.emit_const(ctx.cur_region, ConstVal::Atom(sym), fact, span));
            Ok(())
        }
        Expr::This => {
            let v = ctx.this_val.ok_or(ElabError::UnresolvedBinding {
                name: SymId(0),
                span,
            })?;
            vals.push(v);
            Ok(())
        }
        Expr::Name(sym) => enter_name(ctx, eid, sym, span, work, vals),
        _ => enter_op_or_coll_expr(ctx, eid, expr, fact, span, work, vals),
    }
}

fn enter_name(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    sym: SymId,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let def_id = match ctx.typed.selected_call(eid) {
        Some(d) => d,
        None => match ctx.resolved.expr_resolution(eid) {
            Some(Resolution::Single(d)) if !ctx.overload_alias_defs.contains(d) => *d,
            Some(Resolution::Single(_) | Resolution::Overload(_)) => {
                return crate::elab::lower_local_decl::lower_zir_overload_alias(
                    ctx, span, work, vals,
                );
            }
            _ => return Err(ElabError::UnresolvedBinding { name: sym, span }),
        },
    };
    if let Some(&v) = ctx.def_values.get(&def_id) {
        vals.push(v);
        return Ok(());
    }
    if let Some(tb) = ctx.top_binds.get(&def_id).cloned() {
        work.push(LowerStep::FinishTopBind {
            def_id,
            tuple_slot: tb.tuple_slot,
            fact: tb.fact,
            span: tb.span,
        });
        work.push(LowerStep::EnterExpr(tb.value_expr));
        return Ok(());
    }
    if let Some(&fid) = ctx.func_ids.get(def_id) {
        let arity = ctx
            .typed
            .rec_summary
            .selected_expr_arities
            .get(&eid)
            .map(|&a| a as usize);
        let lam = eta_wrap_func(ctx, def_id, fid, arity, span)?;
        vals.push(lam);
        return Ok(());
    }
    crate::elab::corpus_helpers::lower_zir_prelude_name(ctx, def_id, sym, span, vals)
}

fn enter_op_or_coll_expr(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    expr: Expr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    if try_enter_dense_family_read(ctx, &expr, &fact, span, work) {
        return Ok(());
    }
    if let Some(res) = try_enter_planned_expr(ctx, eid, &expr, &fact, span, work, vals) {
        return res;
    }
    match expr {
        Expr::Unary { op, operand } => {
            work.extend([
                LowerStep::FinishUnary { op, fact, span },
                LowerStep::PopNonTail,
            ]);
            ctx.non_tail_depth += 1;
            work.push(LowerStep::EnterExpr(operand));
            Ok(())
        }
        Expr::Binary { op, lhs, rhs } if matches!(op, BinOp::And | BinOp::Or) => {
            if is_pruned_short_circuit_rhs(ctx.ast, ctx.typed, op, lhs, rhs) {
                work.push(LowerStep::EnterExpr(lhs));
                return Ok(());
            }
            let is_and = op == BinOp::And;
            work.extend([
                LowerStep::AfterShortCircuitLhs {
                    is_and,
                    rhs,
                    fact,
                    span,
                },
                LowerStep::PopNonTail,
                LowerStep::EnterExpr(lhs),
            ]);
            ctx.non_tail_depth += 1;
            Ok(())
        }
        Expr::Binary {
            op: BinOp::Reduce,
            lhs,
            rhs,
        } => crate::elab::lower_reduce::enter_zir_reduce(ctx, eid, lhs, rhs, fact, span, work),
        Expr::Binary { op, lhs, rhs } => {
            work.extend([
                LowerStep::FinishBinary { op, fact, span },
                LowerStep::PopNonTail,
                LowerStep::EnterExpr(rhs),
                LowerStep::EnterExpr(lhs),
            ]);
            ctx.non_tail_depth += 1;
            Ok(())
        }
        Expr::Annotated { expr: inner, .. } => {
            crate::elab::reduce_par_lower::enter_zir_annotated(ctx, eid, inner, fact, span, work)
        }
        Expr::ParBool { op, operands } => crate::elab::lower_par_bool::enter_zir_par_bool(
            ctx,
            (eid, op, operands, fact, span),
            work,
            vals,
        ),
        other => enter_coll_or_is_expr(ctx, eid, other, fact, span, work, vals),
    }
}

fn bool_res(r: Result<bool, ElabError>) -> Option<Result<(), ElabError>> {
    match r {
        Ok(true) => Some(Ok(())),
        Ok(false) => None,
        Err(e) => Some(Err(e)),
    }
}

fn try_enter_planned_expr(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    expr: &Expr,
    fact: &EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Option<Result<(), ElabError>> {
    let r3 = try_enter_r3_wire_expr(ctx, eid, fact.clone(), span, work, vals);
    if let Some(r) = bool_res(r3) {
        return Some(r);
    }
    let r7 = crate::elab::lower_r7_wire::try_enter_r7_zir_expr(ctx, eid, expr, fact, span, work);
    if let Some(r) = bool_res(r7) {
        return Some(r);
    }
    let (e, f) = (expr.clone(), fact.clone());
    if let Some(p) = ctx.typed.remap_plan(eid).cloned() {
        Some(enter_remap_op(ctx, eid, p, e, f, span, work))
    } else if let Some(p) = ctx.typed.join_plan(eid).cloned() {
        Some(enter_r3_join(ctx, p, e, f, span, work))
    } else if let Some(p) = ctx.typed.scan_plan(eid).cloned() {
        Some(enter_r3_scan(ctx, eid, p, e, f, span, work))
    } else if let Some(p) = ctx.typed.streams.get(eid) {
        Some(crate::elab::lower_stream::enter_stream_op(
            ctx, p, e, f, span, work,
        ))
    } else if let Some(cop) = ctx.typed.coll_op(eid) {
        Some(enter_coll_op(ctx, eid, cop, e, f, span, work))
    } else if let Some(p) = ctx.typed.order_plan(eid).cloned() {
        bool_res(enter_r3_order(ctx, p, e, f, span, work))
    } else {
        None
    }
}

fn enter_coll_or_is_expr(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    expr: Expr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let is_array = matches!(expr, Expr::Array(_));
    match expr {
        Expr::Tuple(items) if items.is_empty() => {
            let unit = EdgeFact::typed(ZirType::Unit);
            vals.push(ctx.emit_const(ctx.cur_region, ConstVal::Unit, unit, span));
            Ok(())
        }
        Expr::Tuple(items) | Expr::Array(items) => {
            let count = items.len();
            let step = if is_array {
                LowerStep::FinishArray { count, fact, span }
            } else {
                LowerStep::FinishTuple { count, fact, span }
            };
            work.extend([step, LowerStep::PopNonTail]);
            ctx.non_tail_depth += 1;
            work.extend(items.iter().rev().copied().map(LowerStep::EnterExpr));
            Ok(())
        }
        Expr::Record(fields) => enter_record_lit(ctx, eid, &fields, fact, span, work),
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            enter_field_access(ctx, eid, receiver, field, fact, span, work)
        }
        Expr::With { base, updates } => enter_with_expr(ctx, base, updates, fact, span, work),
        Expr::Is {
            expr: target,
            negated,
            ty,
        } => enter_is_expr(ctx, eid, (target, negated, ty), fact, span, work),
        Expr::Range { start, kind, end } => {
            let step = LowerStep::Coll(CollStep::Range {
                inclusive: kind == RangeKind::Through,
                has_end: end.is_some(),
                fact,
                span,
            });
            work.extend([step, LowerStep::PopNonTail]);
            ctx.non_tail_depth += 1;
            if let Some(e) = end {
                work.push(LowerStep::EnterExpr(e));
            }
            work.push(LowerStep::EnterExpr(start));
            Ok(())
        }
        _ => enter_ctrl_or_call_expr(ctx, eid, expr, fact, span, work, vals),
    }
}

fn enter_is_expr(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    (target, negated, ty): (ExprId, bool, zed_syntax::ast::TypeId),
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let Some(kind) = crate::interval_set::classify_is_expr(ctx.typed, ctx.ast, eid, negated, ty)
    else {
        return Err(ElabError::UnsupportedExpr {
            kind: "dynamic non-atom `is` type test",
            span,
        });
    };
    let step = LowerStep::FinishIs {
        negated,
        kind,
        fact,
        span,
    };
    work.extend([step, LowerStep::PopNonTail, LowerStep::EnterExpr(target)]);
    ctx.non_tail_depth += 1;
    Ok(())
}

fn enter_ctrl_or_call_expr(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    expr: Expr,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    match expr {
        Expr::Block { tail, .. } => {
            work.push(LowerStep::EnterBlock {
                stmts: BlockStmtSlice::full(ctx.ast, eid),
                tail,
                prefix_discard: None,
                fact,
                span,
            });
            Ok(())
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            enter_if_expr(ctx, cond, then_branch, else_branch, fact, span, work, vals);
            Ok(())
        }
        Expr::Lambda { params, body } => {
            work.push(LowerStep::EnterLambda {
                id: Some(eid),
                params,
                body,
                fn_fact: fact,
                span,
            });
            Ok(())
        }
        Expr::Call { callee, args } => enter_call(ctx, eid, callee, &args, fact, span, work),
        Expr::MethodCall { receiver, args, .. } => {
            enter_method_call(ctx, eid, receiver, &args, fact, span, work)
        }
        Expr::MutMethodCall { .. } => {
            let mode = crate::elab::lower_mut_method::ZirMutMode::ExprOnly;
            crate::elab::lower_mut_method::enter_zir_mut_method(ctx, eid, mode, work)
        }
        Expr::InfixCall { lhs, rhs, .. } => enter_infix_call(ctx, eid, lhs, rhs, fact, span, work),
        Expr::Else { expr: base, arms } => {
            work.push(LowerStep::EnterElse {
                base,
                arms,
                out_fact: fact,
                span,
            });
            Ok(())
        }
        Expr::Match { scrutinee, arms } => {
            work.push(LowerStep::EnterMatch {
                scrutinee,
                arms,
                out_fact: fact,
                span,
            });
            Ok(())
        }
        Expr::WithFacet { .. } => enter_must_consume_expr(ctx, eid, span, work),
        Expr::Without { base, .. } => {
            work.push(LowerStep::EnterExpr(base));
            Ok(())
        }
        _ => Err(ElabError::UnsupportedExpr {
            kind: "non-R1 expression",
            span,
        }),
    }
}

fn enter_method_call(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    receiver: ExprId,
    args: &[CallArg],
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    if ctx.typed.rec_fold_plan(eid).is_some() || ctx.typed.rec_map_plan(eid).is_some() {
        return Err(ElabError::UnsupportedExpr {
            kind: "recursive .fold/.map outside generation-aware lowering",
            span,
        });
    }
    enter_selected_call(ctx, eid, Some(receiver), args, fact, span, work)
}

fn enter_infix_call(
    ctx: &mut ZirLowerer<'_>,
    eid: ExprId,
    lhs: ExprId,
    rhs: ExprId,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let args = [
        CallArg {
            label: None,
            value: Some(lhs),
            span,
        },
        CallArg {
            label: None,
            value: Some(rhs),
            span,
        },
    ];
    enter_selected_call(ctx, eid, None, &args, fact, span, work)
}

pub(crate) fn exec_stmt(
    ctx: &mut ZirLowerer<'_>,
    sid: StmtId,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let stmt = ctx
        .ast
        .stmt(sid)
        .ok_or(ElabError::MissingAstNode {
            kind: "stmt",
            id: sid.0,
        })?
        .clone();
    let span = ctx.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    match stmt {
        Stmt::Bind { targets, value, .. } => {
            work.extend([
                LowerStep::FinishBindStmt { targets, span },
                LowerStep::PopNonTail,
                LowerStep::EnterExpr(value),
            ]);
            ctx.non_tail_depth += 1;
        }
        Stmt::Return(exprs) => {
            crate::elab::lower_expr_ctrl::exec_return_stmt(ctx, &exprs, span, work)?;
        }
        Stmt::Expr(e) => {
            work.extend([
                LowerStep::PopDiscard,
                LowerStep::PopNonTail,
                LowerStep::EnterExpr(e),
            ]);
            ctx.non_tail_depth += 1;
        }
        Stmt::Push { target, value: e } => {
            let ack = ctx.ast.stmt_ack_target(sid);
            push_zir_push_stmt(ctx, Some(&target), ack, e, span, work, vals);
        }
        Stmt::Emit { target, value: e } => {
            push_zir_push_stmt(ctx, target.as_ref(), None, e, span, work, vals);
        }
        Stmt::Decl(did) => exec_zir_local_decl(ctx, did, span, work, vals)?,
        Stmt::IndexedDef {
            name,
            keys,
            value,
            boundaries,
        } => {
            let key = crate::gen_check::IndexedDefKey::Stmt(sid);
            exec_zir_indexed_def(ctx, (key, None, name, span), (&keys, value, &boundaries))?;
        }
        Stmt::Initial { .. } | Stmt::While(_) | Stmt::Until(_) | Stmt::Break => {
            let kind = "generation statement";
            return Err(ElabError::UnsupportedExpr { kind, span });
        }
        Stmt::Error => {}
    }
    Ok(())
}
