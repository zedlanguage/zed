//! Uniform four-form block normalization, trailing-effect atom guarding, and
//! `zed-kernel` block-ending planning shared by [`ZirLowerer`] and
//! [`KernelLowerer`].

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId, Stmt};
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionKind, ValueId, ZirType};

use super::{emit_zir_form2_record, is_stmt_only_expr, saved_block_val};
use crate::block_check::BlockForm;
use crate::elab::ElabError;
use crate::elab::block_plan::{
    BlockEnding, BlockPlan, BlockStmtSlice, BranchSpec, expr_always_returns, expr_has_loose_atoms,
    plan_block_with_types,
};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_flow::push_kprefix_stmt;
use crate::elab::kernel_bridge_step::{KBlockItem, KStep};
use crate::elab::lower_discard::{DiscardGuardStep, classify_kdiscard_item};
use crate::elab::lower_expr_step::{LowerStep, ScopeMark, ZirLowerer, pop_val};
use crate::env::TypedUnit;

/// Result of normalizing a uniform-checked block's statements and tail across
/// Forms 0–3, including collapsed Form 2 blocks and bare values followed by
/// statement-only effects or `local` statements.
pub(crate) struct NormalizedBlock {
    pub(crate) stmts: BlockStmtSlice,
    pub(crate) tail: Option<ExprId>,
    pub(crate) post_stmts: BlockStmtSlice,
    pub(crate) post_tail: Option<ExprId>,
}

impl NormalizedBlock {
    #[must_use]
    pub(crate) const fn raw(stmts: BlockStmtSlice, tail: Option<ExprId>) -> Self {
        Self {
            stmts,
            tail,
            post_stmts: BlockStmtSlice::empty(stmts.block_expr),
            post_tail: None,
        }
    }

    #[must_use]
    pub(crate) const fn has_post(&self) -> bool {
        self.post_stmts.len() > 0 || self.post_tail.is_some()
    }
}

/// Normalizes a uniform-checked block's statement slice and optional tail.
///
/// Handles:
/// - Form 1/3 bare values (unsemicoloned `tail` or semicoloned `Stmt::Expr`),
///   even when followed by trailing statement-only effects or `local` bindings;
/// - Collapsed Form 2 blocks wrapping a Form 2 `if`/`match`/block (with or
///   without `;` or trailing Form 0 effects);
/// - Direct Form 2 blocks with a trailing statement-only `tail` expression.
#[must_use]
pub(crate) fn normalize_uniform_block(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    stmts: BlockStmtSlice,
    tail: Option<ExprId>,
) -> NormalizedBlock {
    let Some(form) = typed.block_form(stmts.block_expr) else {
        return NormalizedBlock::raw(stmts, tail);
    };
    if matches!(form, BlockForm::Empty) {
        return NormalizedBlock::raw(stmts, tail);
    }
    let slice = stmts.resolve(ast);
    if slice
        .iter()
        .any(|&s| matches!(ast.stmt(s), Some(Stmt::Return(_))))
    {
        return NormalizedBlock::raw(stmts, tail);
    }
    if let Some(t) = tail
        && !is_stmt_only_expr(ast, resolved, typed, interner, t)
    {
        return NormalizedBlock::raw(stmts, Some(t));
    }
    let post_tail = tail;
    if let Some((idx, bare_e)) =
        slice
            .iter()
            .enumerate()
            .find_map(|(i, &sid)| match ast.stmt(sid) {
                Some(Stmt::Expr(e)) if !is_stmt_only_expr(ast, resolved, typed, interner, *e) => {
                    Some((i, *e))
                }
                _ => None,
            })
    {
        if expr_always_returns(ast, bare_e) {
            return NormalizedBlock::raw(stmts, tail);
        }
        return NormalizedBlock {
            stmts: stmts.subrange(0, idx),
            tail: Some(bare_e),
            post_stmts: stmts.suffix_from(idx + 1),
            post_tail,
        };
    }
    NormalizedBlock {
        stmts,
        tail: None,
        post_stmts: BlockStmtSlice::empty(stmts.block_expr),
        post_tail,
    }
}

/// Plans an unsemicoloned diverging `tail` expression (`if c { return ...; }`,
/// two-armed diverging `if`, or always-returning block) as a tail-position
/// [`BlockEnding`] whose surviving branch falls through to `block_expr`'s
/// saved bare value or Form 2 record.
#[must_use]
pub(crate) fn try_plan_diverging_tail(
    ast: &AstArena,
    eid: ExprId,
    block_expr: ExprId,
    span: Span,
) -> Option<BlockEnding> {
    let empty_rest = BlockStmtSlice::empty(block_expr);
    if let Some(Expr::If {
        cond,
        then_branch,
        else_branch,
    }) = ast.expr(eid)
    {
        let then_ret = expr_always_returns(ast, *then_branch);
        let else_ret = else_branch.is_some_and(|eb| expr_always_returns(ast, eb));
        if then_ret && else_ret {
            return Some(BlockEnding::Tail(Some(eid)));
        }
        if then_ret {
            let rest = BranchSpec::Seq {
                stmts: empty_rest,
                tail: None,
                prefix_discard: *else_branch,
                span,
            };
            return Some(BlockEnding::GuardIf {
                cond: *cond,
                then_spec: BranchSpec::Expr(*then_branch),
                else_spec: rest,
                span: ast.expr_span(eid).unwrap_or(span),
            });
        }
        if let Some(eb) = else_branch
            && else_ret
        {
            let rest = BranchSpec::Seq {
                stmts: empty_rest,
                tail: None,
                prefix_discard: Some(*then_branch),
                span,
            };
            return Some(BlockEnding::GuardIf {
                cond: *cond,
                then_spec: rest,
                else_spec: BranchSpec::Expr(*eb),
                span: ast.expr_span(eid).unwrap_or(span),
            });
        }
    } else if expr_always_returns(ast, eid) {
        return Some(BlockEnding::Tail(Some(eid)));
    }
    None
}

/// Resolves the ending of a post-continuation block slice: upgrades diverging
/// `Tail(Some(eff))` into tail-position control flow and demotes non-diverging
/// trailing effects to `post_tail`.
pub(crate) fn resolve_post_seq_tail(
    ast: &AstArena,
    ending: &mut BlockEnding,
    block_expr: ExprId,
    span: Span,
) -> Option<ExprId> {
    let BlockEnding::Tail(Some(eff)) = *ending else {
        return None;
    };
    if let Some(div) = try_plan_diverging_tail(ast, eff, block_expr, span) {
        *ending = div;
        None
    } else {
        *ending = BlockEnding::Tail(None);
        Some(eff)
    }
}

/// Finalizes a ZIR block after its trailing non-diverging `post_tail` effect
/// has evaluated, propagating loose failure atoms when `check_atom` is set and
/// otherwise returning the saved bare value or synthesized Form 2 record.
pub(crate) fn finish_zir_post_effect(
    ctx: &mut ZirLowerer<'_>,
    block_expr: ExprId,
    check_atom: bool,
    fact: EdgeFact,
    mark: ScopeMark,
    span: Span,
    vals: &mut Vec<ValueId>,
) {
    let eff_val = pop_val(vals);
    let early = ctx.block_returns.pop().flatten();
    let res = if !check_atom {
        resolve_post_ok_val(ctx, ctx.cur_region, block_expr, early, fact, span)
    } else {
        let parent = ctx.cur_region;
        let is_atom = ctx.emit_prim(
            parent,
            PrimOp::IsAnyAtom,
            &[eff_val],
            EdgeFact::typed(ZirType::Bool),
            span,
        );
        let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let ok_val = resolve_post_ok_val(ctx, br_ok, block_expr, early, fact.clone(), span);
        ctx.set_region_results(br_ok, &[ok_val]);
        let (br_err, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        ctx.set_region_results(br_err, &[eff_val]);
        ctx.emit_gamma(
            parent,
            is_atom,
            &[],
            &[br_ok, br_err],
            &EdgeFact::unknown(),
            span,
        )
    };
    ctx.rollback_scope(mark);
    vals.push(res);
}

fn resolve_post_ok_val(
    ctx: &mut ZirLowerer<'_>,
    reg: zed_zir::RegionId,
    block_expr: ExprId,
    early: Option<ValueId>,
    fact: EdgeFact,
    span: Span,
) -> ValueId {
    if let Some(v) = early.or_else(|| saved_block_val(ctx, block_expr)) {
        return v;
    }
    if let Some(v) = emit_zir_form2_record(ctx, reg, block_expr, fact, span) {
        return v;
    }
    ctx.emit_const(reg, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), span)
}

/// Plans a ZIR block with uniform four-form normalization, handling active
/// post-continuation slices, prefix-guard fallbacks, and diverging Form 2 tails.
#[must_use]
pub(crate) fn plan_zir_block_with_norm(
    ctx: &ZirLowerer<'_>,
    stmts: BlockStmtSlice,
    tail: Option<ExprId>,
    prefix_discard: Option<ExprId>,
    span: Span,
) -> (Option<ExprId>, BlockPlan, BlockStmtSlice, Option<ExprId>) {
    let empty_post = BlockStmtSlice::empty(stmts.block_expr);
    if saved_block_val(ctx, stmts.block_expr).is_some() {
        let (pd, mut p) =
            plan_block_with_types(ctx.ast, ctx.typed, stmts, tail, prefix_discard, span);
        let post_tail = resolve_post_seq_tail(ctx.ast, &mut p.ending, stmts.block_expr, span);
        return (pd, p, empty_post, post_tail);
    }
    let norm = normalize_uniform_block(ctx.ast, ctx.resolved, ctx.typed, ctx.interner, stmts, tail);
    let (pd, mut p) = plan_block_with_types(
        ctx.ast,
        ctx.typed,
        norm.stmts,
        norm.tail,
        prefix_discard,
        span,
    );
    if !matches!(p.ending, BlockEnding::Tail(_)) && (norm.has_post() || norm.tail != tail) {
        let (pd2, p2) =
            plan_block_with_types(ctx.ast, ctx.typed, stmts, tail, prefix_discard, span);
        return (pd2, p2, empty_post, None);
    }
    let mut post_tail = norm.post_tail;
    if matches!(p.ending, BlockEnding::Tail(None))
        && norm.post_stmts.len() == 0
        && let Some(eff) = post_tail
        && let Some(div) = try_plan_diverging_tail(ctx.ast, eff, stmts.block_expr, span)
    {
        p.ending = div;
        post_tail = None;
    }
    (pd, p, norm.post_stmts, post_tail)
}

/// Schedules the post-continuation (`BeginPostSeq` / `FinishPostEffect`) or
/// standard [`LowerStep::FinishBlock`] for a ZIR block.
#[expect(
    clippy::too_many_arguments,
    reason = "block-finish scheduler takes ctx, block metadata, ending, post slices, fact, mark, span, and worklist"
)]
pub(crate) fn schedule_zir_block_finish(
    ctx: &mut ZirLowerer<'_>,
    block_expr: ExprId,
    ending: &BlockEnding,
    post_stmts: BlockStmtSlice,
    post_tail: Option<ExprId>,
    fact: EdgeFact,
    mark: ScopeMark,
    span: Span,
    work: &mut Vec<LowerStep>,
) {
    if matches!(ending, BlockEnding::Tail(Some(_))) && (post_stmts.len() > 0 || post_tail.is_some())
    {
        work.push(LowerStep::DiscardGuard(Box::new(
            DiscardGuardStep::PopSavedPostVal { mark },
        )));
        work.push(LowerStep::DiscardGuard(Box::new(
            DiscardGuardStep::BeginPostSeq {
                stmts: post_stmts,
                tail: post_tail,
                fact,
                span,
            },
        )));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
    } else if matches!(ending, BlockEnding::Tail(None))
        && let Some(eff) = post_tail
    {
        let check_atom = expr_has_loose_atoms(ctx.typed, eff);
        work.push(LowerStep::DiscardGuard(Box::new(
            DiscardGuardStep::FinishPostEffect {
                block_expr,
                check_atom,
                fact,
                mark,
                span,
            },
        )));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(eff));
    } else {
        let has_result = matches!(
            ending,
            BlockEnding::Tail(Some(_))
                | BlockEnding::GuardIf { .. }
                | BlockEnding::GuardDiscard { .. }
        );
        work.push(LowerStep::FinishBlock {
            block_expr,
            has_result,
            fact,
            mark,
            span,
        });
    }
}

/// Schedules a planned [`BlockEnding`] onto the ZIR lowering worklist.
pub(crate) fn push_zir_block_ending(
    ctx: &mut ZirLowerer<'_>,
    ending: BlockEnding,
    fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) {
    match ending {
        BlockEnding::Tail(Some(t)) => work.push(LowerStep::EnterExpr(t)),
        BlockEnding::Tail(None) => {}
        BlockEnding::DirectReturn(sid) => work.push(LowerStep::ExecStmt(sid)),
        BlockEnding::GuardIf {
            cond,
            then_spec,
            else_spec,
            span: ispan,
        } => {
            work.push(LowerStep::AfterIfCond {
                then_br: then_spec,
                else_br: else_spec,
                fact,
                span: ispan,
            });
            work.push(LowerStep::PopNonTail);
            ctx.non_tail_depth += 1;
            work.push(LowerStep::EnterExpr(cond));
        }
        BlockEnding::GuardDiscard {
            value_expr,
            targets,
            wild_tuple_slots,
            rest_stmts,
            tail: rest_tail,
            stmt_span,
        } => {
            work.push(LowerStep::DiscardGuard(Box::new(
                DiscardGuardStep::AfterValue {
                    targets,
                    wild_tuple_slots,
                    rest_stmts,
                    tail: rest_tail,
                    block_fact: fact,
                    stmt_span,
                    block_span: span,
                },
            )));
            work.push(LowerStep::PopNonTail);
            ctx.non_tail_depth += 1;
            work.push(LowerStep::EnterExpr(value_expr));
        }
    }
}

/// Binds the bare value into a fresh synthetic variable and schedules the
/// trailing `(post_stmts, post_tail)` slice in tail position for `zed-kernel`.
pub(crate) fn schedule_kblock_bare_and_post(
    ctx: &mut KernelLowerer<'_>,
    bare_e: ExprId,
    post: (BlockStmtSlice, Option<ExprId>),
    span: Span,
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
    ending_steps: &mut Vec<KStep>,
) {
    let (post_stmts, post_tail) = post;
    let bare_tmp = ctx.fresh_sym();
    ctx.gen_state
        .saved_block_vars
        .push((post_stmts.block_expr, bare_tmp));
    items.push(KBlockItem::BindDef {
        sym: bare_tmp,
        span,
    });
    stmt_chunks.push(vec![
        KStep::PopNonTail,
        KStep::EnterExpr(bare_e),
        KStep::PushNonTail,
    ]);
    ending_steps.push(KStep::EnterKBlock {
        stmts: post_stmts,
        tail: post_tail,
        prefix_discard: None,
        span,
    });
}

/// Collects `prefix_discard` and `prefix_stmts` items/chunks for a `zed-kernel`
/// block and returns their `item_ranges` for declaration ordering.
pub(crate) fn collect_kblock_prefix_chunks(
    ctx: &mut KernelLowerer<'_>,
    prefix_discard: Option<ExprId>,
    prefix_stmts: BlockStmtSlice,
    span: Span,
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
) -> Result<Vec<(usize, usize)>, ElabError> {
    let mut item_ranges = Vec::new();
    if let Some(pe) = prefix_discard {
        let start = items.len();
        let pspan = ctx.ast.expr_span(pe).unwrap_or(span);
        items.push(classify_kdiscard_item(ctx, pe, pspan));
        stmt_chunks.push(vec![
            KStep::PopNonTail,
            KStep::EnterExpr(pe),
            KStep::PushNonTail,
        ]);
        item_ranges.push((start, items.len()));
    }
    for &sid in prefix_stmts.resolve(ctx.ast) {
        let item_start = items.len();
        let chunk_start = stmt_chunks.len();
        push_kprefix_stmt(ctx, sid, span, items, stmt_chunks)?;
        if stmt_chunks.len() > chunk_start {
            item_ranges.push((item_start, items.len()));
        }
    }
    Ok(item_ranges)
}
