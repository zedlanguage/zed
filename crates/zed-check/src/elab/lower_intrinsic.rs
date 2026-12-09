//! Elaboration hooks for `@intrinsic("<id>")`, `@cryptosafe`, and
//! `target::has_intrinsic("<id>")` into ZIR and `zed-kernel`
//! (`R9-04b/target-intrinsics-rust`, `design/05-04 §5b.1 & §5b.5`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Decl, DeclId, Expr, ExprId, Stmt};
use zed_zir::{EdgeFact, FuncId, ZirType};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};
use crate::elab::ElabError;
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KCallKind, KStep};
use crate::elab::lower_expr_step::{CallFinishKind, LowerStep, ZirLowerer};
use crate::intrinsics::{
    decl_has_cryptosafe_annot, extract_decl_intrinsic_annot, parse_intrinsic_annot_id,
    parse_target_has_intrinsic_call,
};

/// Returns `true` iff `root` contains any expression-level `@cryptosafe`
/// annotation, `with cryptosafe(...)` facet, or nested `@cryptosafe` declaration.
pub(crate) fn expr_contains_cryptosafe(ast: &AstArena, interner: &Interner, root: ExprId) -> bool {
    let mut stack = vec![root];
    let mut kids = Vec::new();
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Annotated { annots, .. }
                if annots
                    .iter()
                    .any(|a| interner.resolve(a.name) == Some("cryptosafe")) =>
            {
                return true;
            }
            Expr::WithFacet { facet, .. } if interner.resolve(*facet) == Some("cryptosafe") => {
                return true;
            }
            Expr::Lambda { params, body } => {
                for p in params {
                    if let Some(d) = p.default {
                        stack.push(d);
                    }
                }
                stack.push(*body);
            }
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts {
                    if let Some(Stmt::Decl(did)) = ast.stmt(sid)
                        && decl_has_cryptosafe_annot(ast, interner, *did)
                    {
                        return true;
                    }
                    if let Some(&Stmt::Decl(mut did)) = ast.stmt(sid) {
                        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
                            did = *decl;
                        }
                        if let Some(Decl::Function { body, .. } | Decl::Method { body, .. }) =
                            ast.decl(did)
                        {
                            stack.push(*body);
                            continue;
                        }
                    }
                    kids.clear();
                    push_stmt_body_exprs(ast, sid, &mut kids);
                    stack.extend(kids.iter().copied());
                }
            }
            _ => {
                kids.clear();
                push_non_block_children(expr, &mut kids);
                stack.extend(kids.iter().copied());
            }
        }
    }
    false
}

/// Records `@intrinsic("<id>")` and `@cryptosafe` tags on `fid` inside the ZIR
/// module, covering declaration-level `@cryptosafe` on functions/methods as
/// well as expression-level `@cryptosafe { ... }` / `with cryptosafe(...)` scopes.
pub(crate) fn record_decl_intrinsic_and_cryptosafe(
    ctx: &mut ZirLowerer<'_>,
    raw_decl: DeclId,
    fid: FuncId,
    body: Option<ExprId>,
) {
    if let Some(annot) = extract_decl_intrinsic_annot(ctx.ast, ctx.interner, raw_decl)
        && let Ok(id) = parse_intrinsic_annot_id(ctx.ast, ctx.interner, annot)
    {
        ctx.builder.record_intrinsic(fid, id);
    }
    if decl_has_cryptosafe_annot(ctx.ast, ctx.interner, raw_decl)
        || body.is_some_and(|b| expr_contains_cryptosafe(ctx.ast, ctx.interner, b))
    {
        ctx.builder.record_cryptosafe(fid);
    }
}

fn bad_target_query_err(span: Span) -> ElabError {
    ElabError::UnsupportedExpr {
        kind: "invalid target::has_intrinsic argument",
        span,
    }
}

/// Schedules ZIR lowering for `target::has_intrinsic("<id>")` inside `enter_call`.
pub(crate) fn try_enter_target_has_intrinsic_zir(
    ctx: &ZirLowerer<'_>,
    call_id: ExprId,
    callee: ExprId,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Option<Result<(), ElabError>> {
    let parsed = parse_target_has_intrinsic_call(ctx.ast, ctx.interner, callee, args)?;
    let Ok(id) = parsed else {
        return Some(Err(bad_target_query_err(span)));
    };
    work.push(LowerStep::FinishCall {
        call_id,
        kind: CallFinishKind::TargetHasIntrinsic(id),
        arg_count: 0,
        ret_fact: EdgeFact::typed(ZirType::Bool),
        span,
    });
    Some(Ok(()))
}

/// Schedules `zed-kernel` lowering for `target::has_intrinsic("<id>")` inside `enter_kcall`.
pub(crate) fn try_enter_target_has_intrinsic_kernel(
    ctx: &KernelLowerer<'_>,
    call_id: ExprId,
    callee: ExprId,
    args: &[CallArg],
    span: Span,
    work: &mut Vec<KStep>,
) -> Option<Result<(), ElabError>> {
    let parsed = parse_target_has_intrinsic_call(ctx.ast, ctx.interner, callee, args)?;
    if parsed.is_err() {
        return Some(Err(bad_target_query_err(span)));
    }
    work.push(KStep::FinishCall {
        call_id,
        kind: KCallKind::TargetHasIntrinsic,
        arg_count: 0,
        span,
    });
    Some(Ok(()))
}
