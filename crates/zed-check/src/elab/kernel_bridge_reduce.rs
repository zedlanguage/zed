//! Iterative `zed-kernel` lowering for surface collection reduction (`lhs >< rhs`).

#![forbid(unsafe_code)]

use zed_kernel::{FoldOp, FoldPolicy, Prim, Term, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::{BinOp, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode, is_subtype};

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KStep, binop_to_kprim, pop_term};
use crate::elab::lower_reduce::{extract_coll_elem_ty, unwrap_op_func};

/// Worklist completion frame for `zed-kernel` lowering of `lhs >< rhs`.
pub(crate) struct KReduceStep {
    pub(crate) op_func: Option<BinOp>,
    pub(crate) use_fdiv: bool,
    pub(crate) concat_prim: Prim,
    pub(crate) span: Span,
}

/// Enqueues `zed-kernel` lowering frames for any binary expression `lhs op rhs`.
pub(crate) fn enter_kernel_binary(
    ctx: &KernelLowerer<'_>,
    op: BinOp,
    lhs: ExprId,
    rhs: ExprId,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    match op {
        BinOp::And | BinOp::Or => {
            work.extend([
                KStep::FinishShortCircuit {
                    is_and: op == BinOp::And,
                    span,
                },
                KStep::PopNonTail,
                KStep::EnterExpr(rhs),
                KStep::EnterExpr(lhs),
                KStep::PushNonTail,
            ]);
            Ok(())
        }
        BinOp::Reduce => enter_kernel_reduce(ctx, lhs, rhs, span, work),
        _ => {
            let use_fdiv = op == BinOp::Div
                && ctx.typed.expr_type(lhs).is_some_and(|t| {
                    let a = &ctx.typed.arena;
                    is_subtype(a, t, a.f64_ty).unwrap_or(false)
                        || is_subtype(a, t, a.f32_ty).unwrap_or(false)
                        || is_subtype(a, t, a.rat_ty).unwrap_or(false)
                });
            work.extend([
                KStep::FinishBinary { op, use_fdiv, span },
                KStep::PopNonTail,
                KStep::EnterExpr(rhs),
                KStep::EnterExpr(lhs),
                KStep::PushNonTail,
            ]);
            Ok(())
        }
    }
}

/// Enqueues `zed-kernel` lowering frames for `lhs >< rhs`.
pub(crate) fn enter_kernel_reduce(
    ctx: &KernelLowerer<'_>,
    lhs: ExprId,
    rhs: ExprId,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let op_func = unwrap_op_func(ctx.ast, rhs);
    let elem_ty = ctx
        .typed
        .expr_type(lhs)
        .and_then(|t| extract_coll_elem_ty(&ctx.typed.arena, t));
    let use_fdiv = op_func == Some(BinOp::Div)
        && elem_ty.is_some_and(|e| {
            is_subtype(&ctx.typed.arena, e, ctx.typed.arena.f64_ty).unwrap_or(false)
                || is_subtype(&ctx.typed.arena, e, ctx.typed.arena.f32_ty).unwrap_or(false)
                || is_subtype(&ctx.typed.arena, e, ctx.typed.arena.rat_ty).unwrap_or(false)
        });
    let concat_prim = elem_ty
        .map(|e| concat_prim_for_elem(&ctx.typed.arena, e))
        .unwrap_or(Prim::Concat);
    work.push(KStep::Reduce(Box::new(KReduceStep {
        op_func,
        use_fdiv,
        concat_prim,
        span,
    })));
    work.push(KStep::PopNonTail);
    if op_func.is_none() {
        work.push(KStep::EnterExpr(rhs));
    }
    work.push(KStep::EnterExpr(lhs));
    work.push(KStep::PushNonTail);
    Ok(())
}

/// Executes a [`KReduceStep`] completion frame, emitting `SeqOrderedValues -> ArrayToFamily -> Fold`.
pub(crate) fn run_kernel_reduce(
    ctx: &mut KernelLowerer<'_>,
    st: KReduceStep,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let fn_term = match st.op_func {
        Some(op) => emit_op_func_klambda(ctx, op, st.use_fdiv, st.concat_prim, st.span)?,
        None => pop_term(vals),
    };
    let lhs_term = pop_term(vals);
    let ordered = ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::SeqOrderedValues,
            args: vec![lhs_term],
        },
        st.span,
    );
    let family = ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::ArrayToFamily,
            args: vec![ordered],
        },
        st.span,
    );
    let fold = ctx.arena.alloc_spanned(
        Term::Fold {
            source: family,
            op: FoldOp::Func {
                func: fn_term,
                consumes_atoms: false,
            },
            identity: None,
            depth: 1,
            policy: FoldPolicy::Unordered,
        },
        st.span,
    );
    vals.push(fold);
    Ok(())
}

fn emit_op_func_klambda(
    ctx: &mut KernelLowerer<'_>,
    op: BinOp,
    use_fdiv: bool,
    concat_prim: Prim,
    span: Span,
) -> Result<TermId, ElabError> {
    let a = ctx.fresh_sym();
    let b = ctx.fresh_sym();
    let va = ctx.arena.alloc_spanned(Term::Var(a), span);
    let vb = ctx.arena.alloc_spanned(Term::Var(b), span);
    let body = match op {
        BinOp::And => {
            let f_lit = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(false)), span);
            ctx.arena.alloc_spanned(
                Term::If {
                    cond: va,
                    then_br: vb,
                    else_br: f_lit,
                },
                span,
            )
        }
        BinOp::Or => {
            let t_lit = ctx.arena.alloc_spanned(Term::Lit(Value::Bool(true)), span);
            ctx.arena.alloc_spanned(
                Term::If {
                    cond: va,
                    then_br: t_lit,
                    else_br: vb,
                },
                span,
            )
        }
        BinOp::Concat => ctx.arena.alloc_spanned(
            Term::Prim {
                prim: concat_prim,
                args: vec![va, vb],
            },
            span,
        ),
        other => {
            let prim = binop_to_kprim(other, use_fdiv, span)?;
            ctx.arena.alloc_spanned(
                Term::Prim {
                    prim,
                    args: vec![va, vb],
                },
                span,
            )
        }
    };
    Ok(ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![a, b],
            body,
        },
        span,
    ))
}

fn concat_prim_for_elem(arena: &TypeArena, root: TypeId) -> Prim {
    if is_subtype(arena, root, arena.bytes_ty).unwrap_or(false) {
        return Prim::BytesConcat;
    }
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        match arena.get(tid) {
            Some(TypeNode::Array { .. }) => {}
            Some(TypeNode::Union(ms)) => stack.extend(ms.iter().copied()),
            _ => return Prim::Concat,
        }
    }
    Prim::SeqConcat
}
