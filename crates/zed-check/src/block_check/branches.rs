//! Branch shape and Form 2 exposed-binding agreement for `if`/`else`,
//! one-armed `if`, `match`, `loop`, and `for` (`design/03-02 §2.1`, `design/03-04 §4.4`).

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Expr, ExprId, InitTarget, InitialInfo, LoopSyntaxSummary, Stmt,
};
use zed_types::TypeId;

use crate::effects::is_builtin_or_unresolved_callee;
use crate::env::TypeEnv;
use crate::gen_check::GenLoopPlan;
use crate::infer::CheckInputs;

use super::analyze::scan_block_items;
use super::diags::{
    UnmaskedBindingInfo, emit_branch_binding_mismatch, emit_branch_shape_mismatch,
    emit_multiple_bare_expressions, emit_one_armed_if_shape_mismatch,
};
use super::dot_diags::{emit_branch_exposed_mismatch, emit_one_armed_exposed_mismatch};
use super::{BlockForm, BranchShape, EmptyBlockCheck};

/// Returns `true` in `O(|direct stmts|)` iff block `id` unconditionally
/// diverges via `diverges` or a direct child recorded in `diverging_exprs`.
pub(super) fn block_always_diverges(
    env: &TypeEnv,
    ast: &AstArena,
    id: ExprId,
    diverges: bool,
) -> bool {
    if diverges {
        return true;
    }
    let Some(Expr::Block { stmts, tail }) = ast.expr(id) else {
        return false;
    };
    let is_div = |e: ExprId| {
        env.blocks
            .diverging_exprs
            .contains(&super::dot_assign::unwrap_annotated(ast, e))
    };
    tail.is_some_and(is_div)
        || stmts
            .iter()
            .any(|&sid| super::dot_assign::stmt_direct_expr(ast, sid).is_some_and(is_div))
}

/// Validates uniform branch shape and Form 2 exposed-binding agreement on `Expr::If`.
pub(crate) fn check_if_uniform_branches(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    then_br: ExprId,
    else_br: Option<ExprId>,
    then_unreachable: bool,
    else_unreachable: bool,
) {
    let if_span = inputs.ast.expr_span(id).unwrap_or_else(Span::synthetic);
    let then_span = inputs.ast.expr_span(then_br).unwrap_or(if_span);
    let Some(eb) = else_br else {
        let then_inner = super::dot_assign::unwrap_annotated(inputs.ast, then_br);
        let then_form = env.blocks.expr_branch_form_in(inputs.ast, then_br);
        if !then_unreachable
            && !env.blocks.diverging_exprs.contains(&then_inner)
            && then_form.branch_shape() != BranchShape::Empty
        {
            if let BlockForm::ExposedRecord(fields) = &then_form
                && super::dot_assign_active(inputs.ast)
            {
                let sp = super::dot_assign::collect_exposed_binding_spans(
                    env, inputs.ast, then_br, None,
                );
                emit_one_armed_exposed_mismatch(env, inputs, if_span, then_span, fields, &sp);
            } else {
                emit_one_armed_if_shape_mismatch(env, if_span, then_span, then_form.branch_shape());
            }
        }
        env.blocks.block_forms.insert(id, BlockForm::Empty);
        return;
    };
    if let Some(chk) = env.blocks.deferred_empty_blocks.get_mut(&eb) {
        chk.is_else_branch_with_if_end = Some(then_span);
    }
    let then_inner = super::dot_assign::unwrap_annotated(inputs.ast, then_br);
    let else_inner = super::dot_assign::unwrap_annotated(inputs.ast, eb);
    let mut reachable = Vec::with_capacity(2);
    if !then_unreachable && !env.blocks.diverging_exprs.contains(&then_inner) {
        reachable.push(then_br);
    }
    if !else_unreachable && !env.blocks.diverging_exprs.contains(&else_inner) {
        reachable.push(eb);
    }
    if reachable.is_empty() {
        env.blocks.diverging_exprs.insert(id);
    }
    let all_arms = [then_br, eb];
    check_branch_forms(env, inputs, id, &reachable, &all_arms, "`if`/`else`");
}

/// Validates uniform branch shape and Form 2 exposed-binding agreement on `Expr::Match`.
pub(crate) fn check_match_uniform_branches(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    reachable_arms: &[ExprId],
) {
    let falling_arms: Vec<ExprId> = reachable_arms
        .iter()
        .copied()
        .filter(|&arm| {
            !env.blocks
                .diverging_exprs
                .contains(&super::dot_assign::unwrap_annotated(inputs.ast, arm))
        })
        .collect();
    if falling_arms.is_empty() && !reachable_arms.is_empty() {
        env.blocks.diverging_exprs.insert(id);
    }
    check_branch_forms(env, inputs, id, &falling_arms, reachable_arms, "`match`");
}

fn check_branch_forms(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    cond_id: ExprId,
    reachable: &[ExprId],
    all_arms: &[ExprId],
    kind: &str,
) {
    let Some(&first) = reachable.first() else {
        let all_empty = !all_arms.is_empty()
            && all_arms.iter().all(|&a| {
                env.blocks.expr_branch_form_in(inputs.ast, a).branch_shape() == BranchShape::Empty
            });
        let form = if all_empty {
            BlockForm::Empty
        } else {
            BlockForm::BareExpr
        };
        env.blocks.block_forms.insert(cond_id, form);
        return;
    };
    let ref_form = env.blocks.expr_branch_form_in(inputs.ast, first);
    let ref_span = inputs.ast.expr_span(first).unwrap_or_else(Span::synthetic);
    for &other in &reachable[1..] {
        let other_form = env.blocks.expr_branch_form_in(inputs.ast, other);
        let other_span = inputs.ast.expr_span(other).unwrap_or(ref_span);
        if other_form.branch_shape() != ref_form.branch_shape() {
            emit_branch_shape_mismatch(
                env,
                ref_span,
                ref_form.branch_shape(),
                other_span,
                other_form.branch_shape(),
                kind,
            );
            continue;
        }
        if let (BlockForm::ExposedRecord(ref_fields), BlockForm::ExposedRecord(other_fields)) =
            (&ref_form, &other_form)
            && ref_fields != other_fields
        {
            report_binding_set_mismatch(
                env,
                inputs,
                ref_span,
                other,
                other_span,
                ref_fields,
                other_fields,
                kind,
            );
        }
    }
    env.blocks.block_forms.insert(cond_id, ref_form);
}

#[expect(
    clippy::too_many_arguments,
    reason = "binding-set diff helper threads env, inputs, branch spans, field slices, and construct label"
)]
fn report_binding_set_mismatch(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ref_span: Span,
    other: ExprId,
    other_span: Span,
    ref_fields: &[SymId],
    other_fields: &[SymId],
    kind: &str,
) {
    let ref_set: FastHashSet<SymId> = ref_fields.iter().copied().collect();
    let other_set: FastHashSet<SymId> = other_fields.iter().copied().collect();
    let missing: Vec<SymId> = ref_fields
        .iter()
        .copied()
        .filter(|s| !other_set.contains(s))
        .collect();
    let extra: Vec<SymId> = other_fields
        .iter()
        .copied()
        .filter(|s| !ref_set.contains(s))
        .collect();
    if super::dot_assign_active(inputs.ast) {
        let only: FastHashSet<SymId> = extra.iter().copied().collect();
        let spans =
            super::dot_assign::collect_exposed_binding_spans(env, inputs.ast, other, Some(&only));
        let (ms, ex) = (&missing, &extra);
        emit_branch_exposed_mismatch(env, inputs, ref_span, other_span, ms, ex, &spans, kind);
        return;
    }
    let extra_spans = collect_direct_binding_spans(inputs.ast, other, &extra);
    emit_branch_binding_mismatch(
        env,
        inputs.interner,
        inputs.source,
        ref_span,
        other_span,
        &missing,
        &extra,
        &extra_spans,
        kind,
    );
}

fn collect_direct_binding_spans(ast: &AstArena, branch: ExprId, extra: &[SymId]) -> Vec<Span> {
    let extra_set: FastHashSet<SymId> = extra.iter().copied().collect();
    let Some(Expr::Block { stmts, .. }) = ast.expr(branch) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for &sid in stmts {
        if let Some(Stmt::Bind {
            local: false,
            targets,
            ..
        }) = ast.stmt(sid)
            && targets
                .iter()
                .all(|t| matches!(t, BindTarget::Name(s) if extra_set.contains(s)))
            && let Some(sp) = ast.stmt_span(sid)
        {
            out.push(sp);
        }
    }
    out
}

/// Input metadata for [`finish_loop_uniform`].
pub(crate) struct LoopUniformInput<'a> {
    pub(crate) id: ExprId,
    pub(crate) body: ExprId,
    pub(crate) span: Span,
    pub(crate) summary: &'a LoopSyntaxSummary,
    pub(crate) body_ty: Option<TypeId>,
}

impl<'a> LoopUniformInput<'a> {
    /// Builds a loop uniform-check input bundle.
    pub(crate) const fn new(
        id: ExprId,
        body: ExprId,
        span: Span,
        summary: &'a LoopSyntaxSummary,
        body_ty: Option<TypeId>,
    ) -> Self {
        Self {
            id,
            body,
            span,
            summary,
            body_ty,
        }
    }
}

/// Applies the uniform four-form block rule to a converged `Expr::Loop` plan.
pub(crate) fn finish_loop_uniform(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    loop_in: LoopUniformInput<'_>,
    plan: &mut GenLoopPlan,
) {
    let local_hidden: FastHashSet<SymId> = loop_in.summary.local_hidden.iter().copied().collect();
    let exposed =
        collect_loop_exposed_bindings(inputs.ast, loop_in.summary, loop_in.span, &local_hidden);
    let scan = scan_block_items(env, inputs, loop_in.body, loop_in.body_ty);
    if scan.bare_exprs.len() >= 2 {
        emit_multiple_bare_expressions(
            env,
            inputs.source,
            scan.bare_exprs[0].1,
            scan.bare_exprs[1].1,
        );
    }
    if !exposed.is_empty() && !scan.bare_exprs.is_empty() {
        let last_bare = scan.bare_exprs[scan.bare_exprs.len() - 1];
        super::dot_diags::emit_bare_with_exposed(env, inputs, &exposed, last_bare.1);
        env.blocks
            .block_forms
            .insert(loop_in.id, BlockForm::BareExpr);
        return;
    }
    if !exposed.is_empty() {
        let mut names: Vec<SymId> = exposed.iter().map(|e| e.name).collect();
        names.sort_by(|a, b| {
            let na = inputs.interner.resolve(*a).unwrap_or("");
            let nb = inputs.interner.resolve(*b).unwrap_or("");
            (na, a.0).cmp(&(nb, b.0))
        });
        names.dedup();
        env.blocks
            .block_forms
            .insert(loop_in.id, BlockForm::ExposedRecord(names));
        return;
    }
    if scan.bare_exprs.is_empty() {
        finalize_empty_loop(env, &loop_in, scan.has_loop_or_stream_effect, plan);
        return;
    }
    let bare_ty = scan.bare_exprs[0].2;
    let form = if scan.has_local_bind || !local_hidden.is_empty() {
        BlockForm::MaskedBareExpr
    } else {
        BlockForm::BareExpr
    };
    env.blocks.block_forms.insert(loop_in.id, form);
    plan.frame_ty = bare_ty;
    plan.result_ty = if plan.guard_atoms != env.arena.never {
        env.arena.union([bare_ty, plan.guard_atoms])
    } else {
        bare_ty
    };
}

fn collect_loop_exposed_bindings(
    ast: &AstArena,
    summary: &LoopSyntaxSummary,
    loop_span: Span,
    local_hidden: &FastHashSet<SymId>,
) -> Vec<UnmaskedBindingInfo> {
    let initial_spans = index_initial_stmt_spans(ast, &summary.initials);
    let mut exposed = Vec::new();
    for &gv in &summary.gen_vars {
        if !local_hidden.contains(&gv) {
            let sp = initial_spans.get(&gv).copied().unwrap_or(loop_span);
            exposed.push(UnmaskedBindingInfo {
                name: gv,
                stmt_span: sp,
                can_prepend_local: false,
            });
        }
    }
    for sl in &summary.step_locals {
        if !sl.local {
            exposed.push(UnmaskedBindingInfo {
                name: sl.name,
                stmt_span: sl.span,
                can_prepend_local: true,
            });
        }
    }
    exposed
}

fn finalize_empty_loop(
    env: &mut TypeEnv,
    loop_in: &LoopUniformInput<'_>,
    body_loop_effect: bool,
    plan: &mut GenLoopPlan,
) {
    let has_effect = body_loop_effect
        || !loop_in.summary.gen_updates.is_empty()
        || loop_in.summary.break_stops().next().is_some();
    env.blocks.block_forms.insert(loop_in.id, BlockForm::Empty);
    env.blocks.deferred_empty_blocks.insert(
        loop_in.id,
        EmptyBlockCheck {
            expr: loop_in.id,
            span: loop_in.span,
            has_loop_or_stream_effect: has_effect,
            is_else_branch_with_if_end: None,
            is_main_body: false,
        },
    );
    plan.frame_ty = env.arena.unit;
    plan.result_ty = if plan.guard_atoms != env.arena.never {
        env.arena.union([env.arena.unit, plan.guard_atoms])
    } else {
        env.arena.unit
    };
}

/// Applies the uniform four-form rule to a finished `Expr::For` expression.
pub(crate) fn finish_for_uniform(
    env: &mut TypeEnv,
    for_id: ExprId,
    body_id: ExprId,
    result_ty: &mut TypeId,
) {
    if env.blocks.is_empty_form(body_id) {
        env.blocks.block_forms.insert(for_id, BlockForm::Empty);
        *result_ty = env.arena.unit;
        if let Some(plan) = env.gen_plans.loops.get_mut(&for_id) {
            plan.result_ty = env.arena.unit;
        }
    } else {
        env.blocks.block_forms.insert(for_id, BlockForm::BareExpr);
    }
}

fn index_initial_stmt_spans(ast: &AstArena, initials: &[InitialInfo]) -> FastHashMap<SymId, Span> {
    let mut map = FastHashMap::default();
    for init in initials {
        let Some(Stmt::Initial { target, .. }) = ast.stmt(init.stmt) else {
            continue;
        };
        let sp = ast.stmt_span(init.stmt).unwrap_or(init.span);
        match target {
            InitTarget::Typed { name, .. } | InitTarget::Indexed { name, .. } => {
                map.entry(*name).or_insert(sp);
            }
            InitTarget::Names(ns) => {
                for &name in ns {
                    map.entry(name).or_insert(sp);
                }
            }
            InitTarget::FrameBoundary { field, .. } => {
                map.entry(*field).or_insert(sp);
            }
        }
    }
    map
}

pub(super) fn expr_has_loop_or_stream_effect(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    eid: ExprId,
) -> bool {
    let mut stack = vec![eid];
    while let Some(cur) = stack.pop() {
        if let Some(chk) = env.blocks.deferred_empty_blocks.get(&cur)
            && chk.has_loop_or_stream_effect
        {
            return true;
        }
        let Some(expr) = inputs.ast.expr(cur) else {
            continue;
        };
        match expr {
            Expr::MutMethodCall { .. } => return true,
            Expr::Call { callee, .. } => {
                if is_builtin_or_unresolved_callee(inputs.resolved, *callee)
                    && matches!(inputs.ast.expr(*callee), Some(Expr::Name(s)) if inputs.interner.resolve(*s) == Some("emit"))
                {
                    return true;
                }
            }
            Expr::MethodCall { method, .. } => {
                if inputs.interner.resolve(*method) == Some("emit") {
                    return true;
                }
            }
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                stack.push(*then_branch);
                if let Some(eb) = else_branch {
                    stack.push(*eb);
                }
            }
            Expr::Match { arms, .. } => {
                for arm in arms {
                    stack.push(arm.body);
                }
            }
            Expr::For { body, .. } | Expr::Loop { body, .. } => stack.push(*body),
            _ => {}
        }
    }
    false
}
