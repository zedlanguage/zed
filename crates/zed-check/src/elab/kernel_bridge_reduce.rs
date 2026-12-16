//! Iterative `zed-kernel` lowering for surface collection reduction (`lhs >< rhs`).

#![forbid(unsafe_code)]

use zed_kernel::{FoldOp, FoldPolicy, Prim, Term, TermId, Value};
use zed_span::Span;
use zed_syntax::ast::{BinOp, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode, is_subtype};

use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KStep, binop_to_kprim, pop_term};
use crate::elab::lower_reduce::unwrap_op_func;
use crate::elab::reduce_par_lower::extract_coll_elem_ty;
use crate::elab::reduce_plan::{
    ParFoldCombiner, SurfaceFoldPolicy, recognize_combiner, recognize_prelude_name,
};

/// Worklist completion frame for `zed-kernel` lowering of `lhs >< rhs`.
pub(crate) struct KReduceStep {
    pub(crate) op_func: Option<BinOp>,
    pub(crate) prelude_comb: Option<ParFoldCombiner>,
    pub(crate) policy: FoldPolicy,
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
    enter_kernel_reduce_with_policy(ctx, lhs, rhs, SurfaceFoldPolicy::Default, span, work)
}

/// Enqueues `zed-kernel` lowering frames for `lhs >< rhs` with an explicit surface policy.
pub(crate) fn enter_kernel_reduce_with_policy(
    ctx: &KernelLowerer<'_>,
    lhs: ExprId,
    rhs: ExprId,
    surface_policy: SurfaceFoldPolicy,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let op_func = unwrap_op_func(ctx.ast, rhs);
    let prelude_comb = recognize_prelude_name(ctx.ast, ctx.resolved, ctx.interner, rhs);
    let is_assoc = recognize_combiner(ctx.ast, ctx.resolved, ctx.interner, rhs, |_| None).is_some();
    let policy = match surface_policy {
        SurfaceFoldPolicy::Compensated => FoldPolicy::Compensated,
        SurfaceFoldPolicy::Exact => FoldPolicy::Exact,
        SurfaceFoldPolicy::CanonicalTree => FoldPolicy::CanonicalTree,
        SurfaceFoldPolicy::Default => {
            if is_assoc {
                FoldPolicy::CanonicalTree
            } else {
                FoldPolicy::Unordered
            }
        }
    };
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
    let skip_rhs = op_func.is_some() || prelude_comb.is_some();
    work.push(KStep::Reduce(Box::new(KReduceStep {
        op_func,
        prelude_comb,
        policy,
        use_fdiv,
        concat_prim,
        span,
    })));
    work.push(KStep::PopNonTail);
    if !skip_rhs {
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
    let fn_term = match (st.op_func, st.prelude_comb) {
        (Some(op), _) => emit_op_func_klambda(ctx, op, st.use_fdiv, st.concat_prim, st.span)?,
        (None, Some(comb)) => emit_prim_klambda(ctx, comb.kernel_prim(), st.span),
        (None, None) => pop_term(vals),
    };
    let lhs_term = pop_term(vals);
    let ordered = ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::SeqOrderedValues,
            args: vec![lhs_term],
        },
        st.span,
    );
    if matches!(st.policy, FoldPolicy::Compensated | FoldPolicy::Exact) {
        let guarded = emit_empty_guarded_special_fold(ctx, ordered, fn_term, st.policy, st.span);
        vals.push(guarded);
        return Ok(());
    }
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
            policy: st.policy,
        },
        st.span,
    );
    vals.push(fold);
    Ok(())
}

fn emit_empty_guarded_special_fold(
    ctx: &mut KernelLowerer<'_>,
    ordered: TermId,
    fn_term: TermId,
    policy: FoldPolicy,
    span: Span,
) -> TermId {
    let ord_sym = ctx.fresh_sym();
    let ord_var = ctx.arena.alloc_spanned(Term::Var(ord_sym), span);
    let len_t = ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::ArrayLen,
            args: vec![ord_var],
        },
        span,
    );
    let zero_t = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Int(zed_num::Int::zero())), span);
    let is_empty = ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::Eq,
            args: vec![len_t, zero_t],
        },
        span,
    );
    let empty_sym = ctx.interner.get("empty").unwrap_or(zed_intern::SymId(0));
    let empty_lit = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::atom(empty_sym)), span);
    let family = ctx.arena.alloc_spanned(
        Term::Prim {
            prim: Prim::ArrayToFamily,
            args: vec![ord_var],
        },
        span,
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
            policy,
        },
        span,
    );
    let body = ctx.arena.alloc_spanned(
        Term::If {
            cond: is_empty,
            then_br: empty_lit,
            else_br: fold,
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Let {
            name: ord_sym,
            value: ordered,
            body,
        },
        span,
    )
}

fn emit_prim_klambda(ctx: &mut KernelLowerer<'_>, prim: Prim, span: Span) -> TermId {
    let a = ctx.fresh_sym();
    let b = ctx.fresh_sym();
    let va = ctx.arena.alloc_spanned(Term::Var(a), span);
    let vb = ctx.arena.alloc_spanned(Term::Var(b), span);
    let body = ctx.arena.alloc_spanned(
        Term::Prim {
            prim,
            args: vec![va, vb],
        },
        span,
    );
    ctx.arena.alloc_spanned(
        Term::Lambda {
            params: vec![a, b],
            body,
        },
        span,
    )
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
        BinOp::And | BinOp::ParAnd => {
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
        BinOp::Or | BinOp::ParOr => {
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
