//! Uniform four-form block elaboration helpers (`design/03-02 §2.1`,
//! `design/03-04 §4.4`) shared by [`ZirLowerer`] and [`KernelLowerer`].

#![forbid(unsafe_code)]

pub(crate) mod block_norm;
pub(crate) mod destruct;
pub(crate) mod kfor;
mod kfor_ops;
mod kfor_wrap;
pub(crate) mod kloop;
mod resolve_check;
pub(crate) mod stdio_push;
pub(crate) mod ty_cache;
pub(crate) mod zloop;

pub(crate) use self::block_norm::{
    collect_kblock_prefix_chunks, finish_zir_post_effect, plan_zir_block_with_norm,
    push_zir_block_ending, resolve_post_seq_tail, schedule_kblock_bare_and_post,
    schedule_zir_block_finish, try_plan_diverging_tail,
};
pub(crate) use self::resolve_check::count_blocking_resolve_errors;
pub use self::resolve_check::prune_uniform_excused_resolve_errors;
pub(crate) use self::ty_cache::TypeFactCache;
pub(crate) use self::zloop::{
    ForDiscardPlan, LoopBodyMode, apply_zir_for_discard_guard, attach_loop_body_mode,
    build_zir_loop_non_record_value, classify_for_stmt_discard, classify_loop_body_mode,
    emit_zir_for_body_val, for_body_has_fallible_discard, is_loop_push_target,
    split_for_body_uniform,
};

use zed_intern::{Interner, SymId};
use zed_kernel::{Term, TermId, Value};
use zed_num::Int;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::block_check::BlockForm;
use crate::effects::{is_builtin_or_unresolved_callee, is_builtin_write_sink_name};
use crate::elab::block_plan::{
    BlockEnding, BlockPlan, BlockStmtSlice, BranchSpec, expr_has_loose_atoms, plan_block,
};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KBlockItem, KStep};
use crate::elab::kernel_bridge_with::wrap_atom_passthrough;
use crate::elab::lower_discard::classify_kdiscard_item;
use crate::elab::lower_expr_step::{ScopeMark, ZirLowerer};
use crate::env::TypedUnit;

/// Boxed finalization payload for [`KStep::FinishBlock`].
pub(crate) struct KBlockFinish {
    pub(crate) block_expr: ExprId,
    pub(crate) bindings: Vec<KBlockItem>,
    pub(crate) has_result: bool,
    pub(crate) pop_saved_var: bool,
    pub(crate) mark: usize,
    pub(crate) span: Span,
}

/// Returns the saved bare value for `block_expr` when lowering its trailing
/// post-continuation in [`ZirLowerer`].
#[must_use]
pub(crate) fn saved_block_val(ctx: &ZirLowerer<'_>, block_expr: ExprId) -> Option<ValueId> {
    ctx.saved_block_vals
        .last()
        .and_then(|&(be, v)| (be == block_expr).then_some(v))
}

/// Returns the saved bare-value symbol for `block_expr` when lowering its
/// trailing post-continuation in [`KernelLowerer`].
#[must_use]
pub(crate) fn saved_block_var(ctx: &KernelLowerer<'_>, block_expr: ExprId) -> Option<SymId> {
    ctx.gen_state
        .saved_block_vars
        .last()
        .and_then(|&(be, s)| (be == block_expr).then_some(s))
}

/// Returns the canonical sorted exposed field names if `block_expr` was
/// classified as Form 2 (`BlockForm::ExposedRecord`).
#[must_use]
pub(crate) fn form2_record_fields(typed: &TypedUnit, block_expr: ExprId) -> Option<&[SymId]> {
    match typed.block_form(block_expr) {
        Some(BlockForm::ExposedRecord(fields)) if !fields.is_empty() => Some(fields.as_slice()),
        _ => None,
    }
}

/// Mirrors `block_check::analyze::is_statement_only_expr` on an immutable
/// [`TypedUnit`] so elaboration classifies bare expressions identically.
#[must_use]
pub(crate) fn is_stmt_only_expr(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    eid: ExprId,
) -> bool {
    if typed.blocks.is_empty_form(eid) {
        return true;
    }
    let Some(expr) = ast.expr(eid) else {
        return false;
    };
    match expr {
        Expr::MutMethodCall { .. } => true,
        Expr::Call { callee, .. } => {
            if let Some(def_id) = typed.selected_call(eid) {
                return is_void_call_def(ast, resolved, typed, interner, def_id, *callee);
            }
            match resolved.expr_resolution(*callee) {
                Some(Resolution::Single(def_id)) => {
                    is_void_call_def(ast, resolved, typed, interner, *def_id, *callee)
                }
                Some(Resolution::Overload(set_id)) => {
                    let cands = resolved.overload_candidates(*set_id);
                    if cands.is_empty() {
                        return false;
                    }
                    for d in cands {
                        if !typed.blocks.empty_defs.contains(d) {
                            return false;
                        }
                    }
                    true
                }
                _ => is_builtin_void_sink_call(ast, resolved, interner, *callee),
            }
        }
        Expr::MethodCall { method, .. } => {
            if let Some(def_id) = typed.selected_call(eid) {
                return typed.blocks.empty_defs.contains(&def_id)
                    || (is_prelude_def(resolved, def_id)
                        && is_builtin_void_sink_method(interner, *method));
            }
            is_builtin_void_sink_method(interner, *method)
        }
        _ => false,
    }
}

fn is_void_call_def(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
    def_id: DefId,
    callee: ExprId,
) -> bool {
    typed.blocks.empty_defs.contains(&def_id)
        || (is_prelude_def(resolved, def_id)
            && is_builtin_void_sink_call(ast, resolved, interner, callee))
}

fn is_prelude_def(resolved: &ResolvedUnit, def_id: DefId) -> bool {
    matches!(
        resolved.defs.get(def_id).map(|info| info.kind),
        Some(DefKind::Prelude { .. })
    )
}

fn is_builtin_void_sink_method(interner: &Interner, method: SymId) -> bool {
    interner
        .resolve(method)
        .is_some_and(|m| is_builtin_write_sink_name(m) || matches!(m, "send" | "emit"))
}

fn is_builtin_void_sink_call(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    callee: ExprId,
) -> bool {
    let Some(Expr::Name(sym)) = ast.expr(callee) else {
        return false;
    };
    is_builtin_or_unresolved_callee(resolved, callee)
        && interner
            .resolve(*sym)
            .is_some_and(|n| is_builtin_write_sink_name(n) || n == "emit")
}

/// Emits a Form 2 `PrimOp::RecordMake` in canonical sorted field order from
/// `ctx.scope_syms` -> `ctx.def_values` BEFORE scope rollback.
#[must_use]
pub(crate) fn emit_zir_form2_record(
    ctx: &mut ZirLowerer<'_>,
    reg: RegionId,
    block_expr: ExprId,
    fact: EdgeFact,
    span: Span,
) -> Option<ValueId> {
    let fields = form2_record_fields(ctx.typed, block_expr)?;
    let mut ops = Vec::with_capacity(fields.len() * 2);
    for &sym in fields {
        let val = ctx
            .scope_syms
            .get(&sym)
            .and_then(|d| ctx.def_values.get(d))
            .copied()
            .unwrap_or_else(|| {
                ctx.emit_const(reg, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), span)
            });
        let tag = ctx.emit_const(
            reg,
            ConstVal::Atom(sym),
            EdgeFact::typed(ZirType::Atom(Some(sym))),
            span,
        );
        ops.push(tag);
        ops.push(val);
    }
    Some(ctx.emit_prim(reg, PrimOp::RecordMake, &ops, fact, span))
}

/// Finalizes a ZIR block, synthesizing a Form 2 exposed-bindings record when
/// the block has no explicit tail or early return, BEFORE rolling back scope.
pub(crate) fn finish_zir_block(
    ctx: &mut ZirLowerer<'_>,
    block_expr: ExprId,
    has_result: bool,
    fact: EdgeFact,
    mark: ScopeMark,
    span: Span,
    vals: &mut Vec<ValueId>,
) {
    let tail_val = if has_result { vals.pop() } else { None };
    let early = ctx.block_returns.pop().flatten();
    let res = early
        .or(tail_val)
        .or_else(|| saved_block_val(ctx, block_expr))
        .or_else(|| emit_zir_form2_record(ctx, ctx.cur_region, block_expr, fact, span))
        .unwrap_or_else(|| {
            ctx.emit_const(
                ctx.cur_region,
                ConstVal::Unit,
                EdgeFact::typed(ZirType::Unit),
                span,
            )
        });
    ctx.rollback_scope(mark);
    vals.push(res);
}

/// Emits a Form 2 `Term::Record` in canonical sorted field order from
/// `ctx.scope_syms` BEFORE scope rollback.
#[must_use]
pub(crate) fn emit_kernel_form2_record(
    ctx: &mut KernelLowerer<'_>,
    block_expr: ExprId,
    span: Span,
) -> Option<TermId> {
    let fields = form2_record_fields(ctx.typed, block_expr)?;
    let mut pairs = Vec::with_capacity(fields.len());
    for &sym in fields {
        let term = match ctx.scope_syms.get(&sym).copied() {
            Some(synth) => ctx.arena.alloc_spanned(Term::Var(synth), span),
            None => ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span),
        };
        pairs.push((sym, term));
    }
    Some(ctx.arena.alloc_spanned(Term::Record(pairs), span))
}

/// Plans a `zed-kernel` block with uniform four-form normalization, falling
/// back to raw `(stmts, tail)` on prefix `GuardIf`/`DirectReturn` and handling
/// active post-continuations and diverging Form 2 tails.
#[must_use]
pub(crate) fn plan_kblock_with_norm(
    ctx: &KernelLowerer<'_>,
    stmts: BlockStmtSlice,
    tail: Option<ExprId>,
    span: Span,
) -> (BlockPlan, BlockStmtSlice, Option<ExprId>) {
    let empty_post = BlockStmtSlice::empty(stmts.block_expr);
    if saved_block_var(ctx, stmts.block_expr).is_some() {
        let mut plan = plan_block(ctx.ast, stmts, tail, span);
        let post_tail = resolve_post_seq_tail(ctx.ast, &mut plan.ending, stmts.block_expr, span);
        return (plan, empty_post, post_tail);
    }
    let norm = block_norm::normalize_uniform_block(
        ctx.ast,
        ctx.resolved,
        ctx.typed,
        ctx.interner,
        stmts,
        tail,
    );
    let mut plan = plan_block(ctx.ast, norm.stmts, norm.tail, span);
    if !matches!(plan.ending, BlockEnding::Tail(_)) && (norm.has_post() || norm.tail != tail) {
        return (plan_block(ctx.ast, stmts, tail, span), empty_post, None);
    }
    let mut post_tail = norm.post_tail;
    if matches!(plan.ending, BlockEnding::Tail(None))
        && norm.post_stmts.len() == 0
        && let Some(eff) = post_tail
        && let Some(div) = try_plan_diverging_tail(ctx.ast, eff, stmts.block_expr, span)
    {
        plan.ending = div;
        post_tail = None;
    }
    (plan, norm.post_stmts, post_tail)
}

/// Pushes a guarded trailing `post_tail` effect and [`KStep::FinishBlock`] for
/// [`KernelLowerer`].
#[expect(
    clippy::too_many_arguments,
    reason = "uniform block finish helper threads ctx, block/pop/tail tuple, items, flags, mark, span, and worklists"
)]
pub(crate) fn push_kblock_finish_uniform(
    ctx: &mut KernelLowerer<'_>,
    block_and_res: (ExprId, bool, Option<ExprId>),
    mut items: Vec<KBlockItem>,
    has_result: bool,
    mark: usize,
    span: Span,
    ending_steps: &mut Vec<KStep>,
    work: &mut Vec<KStep>,
) {
    let (block_expr, pop_saved_var, post_tail) = block_and_res;
    if let Some(eff) = post_tail {
        let espan = ctx.ast.expr_span(eff).unwrap_or(span);
        items.push(classify_kdiscard_item(ctx, eff, espan));
        ending_steps.extend([KStep::PopNonTail, KStep::EnterExpr(eff), KStep::PushNonTail]);
    }
    work.push(KStep::FinishBlock(Box::new(KBlockFinish {
        block_expr,
        bindings: items,
        has_result,
        pop_saved_var,
        mark,
        span,
    })));
}

/// Pushes a planned [`BranchSpec`] onto a `zed-kernel` lowering worklist.
pub(crate) fn push_kbranch_spec(spec: BranchSpec, out: &mut Vec<KStep>) {
    match spec {
        BranchSpec::Expr(eid) => out.push(KStep::EnterExpr(eid)),
        BranchSpec::Seq {
            stmts,
            tail,
            prefix_discard,
            span,
        } => out.push(KStep::EnterKBlock {
            stmts,
            tail,
            prefix_discard,
            span,
        }),
        BranchSpec::Unit => {}
    }
}

/// Computes the default result body of a `zed-kernel` block when `!has_result`.
#[must_use]
pub(crate) fn finish_kblock_default_body(
    ctx: &mut KernelLowerer<'_>,
    block_expr: ExprId,
    span: Span,
) -> TermId {
    if let Some(sym) = saved_block_var(ctx, block_expr) {
        return ctx.arena.alloc_spanned(Term::Var(sym), span);
    }
    emit_kernel_form2_record(ctx, block_expr, span)
        .unwrap_or_else(|| ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span))
}

/// Lowers a builtin print/println/eprint/eprintln sink call in `zed-kernel`
/// while strictly evaluating `arg_term` before returning `()`.
#[must_use]
pub(crate) fn emit_kprint_sink(
    ctx: &mut KernelLowerer<'_>,
    arg_term: TermId,
    span: Span,
) -> TermId {
    let tmp = ctx.fresh_sym();
    let unit = ctx.arena.alloc_spanned(Term::Lit(Value::Unit), span);
    ctx.arena.alloc_spanned(
        Term::Let {
            name: tmp,
            value: arg_term,
            body: unit,
        },
        span,
    )
}

/// Returns `true` iff a top-level function is an unannotated `main` with a
/// Form 0 (functionally empty, `writesExternal`) body whose implicit exit
/// status is `0` (`design/03-02 §2.1`).
#[must_use]
pub(crate) fn is_implicit_exit0_main(
    typed: &TypedUnit,
    interner: &Interner,
    name: SymId,
    has_ret_ann: bool,
    body_expr: ExprId,
) -> bool {
    !has_ret_ann && interner.resolve(name) == Some("main") && typed.blocks.is_empty_form(body_expr)
}

/// Wraps a Form 0 `main` ZIR body value so it yields implicit exit status `0`
/// (propagating any loose failure atom if the body can yield one).
#[must_use]
pub(crate) fn wrap_zir_implicit_exit0_main(
    ctx: &mut ZirLowerer<'_>,
    body_expr: ExprId,
    body_val: ValueId,
    span: Span,
) -> ValueId {
    let int_f = EdgeFact::typed(ZirType::Int);
    if !expr_has_loose_atoms(ctx.typed, body_expr) {
        return ctx.emit_const(ctx.cur_region, ConstVal::Int(Int::from(0)), int_f, span);
    }
    let parent = ctx.cur_region;
    let is_atom = ctx.emit_prim(
        parent,
        PrimOp::IsAnyAtom,
        &[body_val],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let zero = ctx.emit_const(br_ok, ConstVal::Int(Int::from(0)), int_f, span);
    ctx.set_region_results(br_ok, &[zero]);
    let (br_err, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    ctx.set_region_results(br_err, &[body_val]);
    ctx.emit_gamma(
        parent,
        is_atom,
        &[],
        &[br_ok, br_err],
        &EdgeFact::unknown(),
        span,
    )
}

/// Wraps a Form 0 `main` `zed-kernel` body term so it evaluates the body and
/// returns implicit exit status `0` (propagating loose failure atoms if any).
#[must_use]
pub(crate) fn wrap_kernel_implicit_exit0_main(
    ctx: &mut KernelLowerer<'_>,
    body_expr: ExprId,
    body_term: TermId,
    span: Span,
) -> TermId {
    let tmp = ctx.fresh_sym();
    let zero = ctx
        .arena
        .alloc_spanned(Term::Lit(Value::Int(Int::from(0))), span);
    let inner = if expr_has_loose_atoms(ctx.typed, body_expr) {
        wrap_atom_passthrough(ctx, tmp, zero, span)
    } else {
        zero
    };
    ctx.arena.alloc_spanned(
        Term::Let {
            name: tmp,
            value: body_term,
            body: inner,
        },
        span,
    )
}

/// Records `def_id` as the implicit exit-0 `main` function on `ctx` when eligible.
pub(crate) fn record_kexit0_main(
    ctx: &mut KernelLowerer<'_>,
    def_id: DefId,
    name: SymId,
    has_ret_ann: bool,
    body_expr: ExprId,
) {
    if is_implicit_exit0_main(ctx.typed, ctx.interner, name, has_ret_ann, body_expr) {
        ctx.exit0_main_def = Some(def_id);
    }
}
