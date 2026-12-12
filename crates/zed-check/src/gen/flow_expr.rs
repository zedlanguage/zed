//! Expression scanning helpers backing [`super::flow::analyze_loop_flow`].

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Expr, ExprId, UnaryOp, is_primed_name, primed_base_name,
};

use crate::gen_check::boundary_expr::push_expr_children;
use crate::gen_check::flow::{CondFrame, FlowScanCtx, LoopFlowAnalysis, ReadOwner, ScanTask};
use crate::gen_check::loop_init::collect_inner_loop_shadows;

pub(crate) fn scan_expr(
    ctx: &FlowScanCtx<'_>,
    eid: ExprId,
    owner: ReadOwner,
    in_until: bool,
    shadowed: &FastHashMap<SymId, u32>,
    tasks: &mut Vec<ScanTask>,
    out: &mut LoopFlowAnalysis,
) {
    let Some(expr) = ctx.arena.expr(eid) else {
        return;
    };
    let span = ctx.arena.expr_span(eid).unwrap_or_else(Span::synthetic);
    match expr {
        Expr::Loop { step_var, body } => {
            let inner = collect_inner_loop_shadows(ctx.arena, ctx.interner, eid, *step_var);
            tasks.push(ScanTask::PopNested);
            tasks.push(ScanTask::PopShadow(inner.clone()));
            push_scan_expr(*body, owner, in_until, tasks);
            tasks.push(ScanTask::PushShadow(inner));
            tasks.push(ScanTask::PushNested(owner));
        }
        Expr::Lambda { params, body } => {
            scan_lambda_expr(params, *body, owner, in_until, tasks);
        }
        Expr::ReadFacet { receiver, facet }
            if ctx.interner.resolve(*facet) == Some("frames")
                && ctx.loop_name.is_some_and(
                    |ln| matches!(ctx.arena.expr(*receiver), Some(Expr::Name(s)) if *s == ln),
                ) =>
        {
            if let ReadOwner::StepLocal(idx) = owner
                && let Some(b) = out.break_dag.bindings.get_mut(idx as usize)
            {
                b.reads_gen_or_frames = true;
            }
        }
        Expr::Name(sym) => {
            if shadowed.get(sym).copied().unwrap_or(0) == 0 {
                record_name_read(ctx, *sym, span, owner, in_until, out);
            }
        }
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            if let Some(ln) = ctx.loop_name
                && matches!(ctx.arena.expr(*receiver), Some(Expr::Name(s)) if *s == ln)
            {
                out.self_loop_reads.push(span);
                return;
            }
            out.lookback_fields.entry(*receiver).or_insert(*field);
            push_scan_expr(*receiver, owner, in_until, tasks);
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = *tail {
                push_scan_expr(t, owner, in_until, tasks);
            }
            for &s in stmts.iter().rev() {
                tasks.push(ScanTask::Stmt {
                    id: s,
                    top_level: false,
                });
            }
        }
        Expr::If { .. } | Expr::Match { .. } => {
            scan_branch_expr(ctx, expr, owner, in_until, tasks, out);
        }
        Expr::For { gens, guard, body } => {
            scan_for_expr(gens, *guard, *body, owner, in_until, tasks);
        }
        _ => push_expr_children_scan(ctx.arena, expr, owner, in_until, tasks),
    }
}

fn push_scan_expr(id: ExprId, owner: ReadOwner, in_until: bool, tasks: &mut Vec<ScanTask>) {
    tasks.push(ScanTask::Expr {
        id,
        owner,
        in_until,
    });
}

fn scan_lambda_expr(
    params: &[zed_syntax::ast::Param],
    body: ExprId,
    owner: ReadOwner,
    in_until: bool,
    tasks: &mut Vec<ScanTask>,
) {
    let names: Vec<SymId> = params.iter().map(|p| p.name).collect();
    tasks.push(ScanTask::PopNested);
    tasks.push(ScanTask::PopShadow(names.clone()));
    push_scan_expr(body, owner, in_until, tasks);
    tasks.push(ScanTask::PushShadow(names));
    tasks.push(ScanTask::PushNested(owner));
    for p in params.iter().rev() {
        if let Some(def_e) = p.default {
            push_scan_expr(def_e, owner, in_until, tasks);
        }
    }
}

fn scan_for_expr(
    gens: &[zed_syntax::ast::ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    owner: ReadOwner,
    in_until: bool,
    tasks: &mut Vec<ScanTask>,
) {
    let mut for_names = Vec::new();
    for g in gens {
        for b in &g.binders {
            if let BindTarget::Name(sym) = *b {
                for_names.push(sym);
            }
        }
    }
    tasks.push(ScanTask::PopNested);
    tasks.push(ScanTask::PopShadow(for_names.clone()));
    push_scan_expr(body, owner, in_until, tasks);
    if let Some(gd) = guard {
        push_scan_expr(gd, owner, in_until, tasks);
    }
    tasks.push(ScanTask::PushShadow(for_names));
    tasks.push(ScanTask::PushNested(owner));
    for g in gens.iter().rev() {
        push_scan_expr(g.iter, owner, in_until, tasks);
    }
}

fn scan_branch_expr(
    ctx: &FlowScanCtx<'_>,
    expr: &Expr,
    owner: ReadOwner,
    in_until: bool,
    tasks: &mut Vec<ScanTask>,
    out: &LoopFlowAnalysis,
) {
    let head = match expr {
        Expr::If { cond, .. } => *cond,
        Expr::Match { scrutinee, .. } => *scrutinee,
        _ => return,
    };
    let (binds, primed) =
        collect_expr_binding_refs(ctx.arena, ctx.interner, head, &out.binding_index);
    let cond_bind = extract_direct_cond_binding(ctx.arena, head, &out.binding_index);
    let head_frame = CondFrame {
        binds,
        prior_breaks: Vec::new(),
        cond_bind,
        primed,
    };
    tasks.push(ScanTask::PopCond);
    match expr {
        Expr::If {
            then_branch,
            else_branch,
            ..
        } => {
            if let Some(eb) = *else_branch {
                push_scan_expr(eb, owner, in_until, tasks);
            }
            push_scan_expr(*then_branch, owner, in_until, tasks);
        }
        Expr::Match { arms, .. } => {
            for arm in arms.iter().rev() {
                if let Some(g) = arm.guard {
                    let (g_binds, g_primed) =
                        collect_expr_binding_refs(ctx.arena, ctx.interner, g, &out.binding_index);
                    let g_cond = extract_direct_cond_binding(ctx.arena, g, &out.binding_index);
                    tasks.push(ScanTask::PopCond);
                    push_scan_expr(arm.body, owner, in_until, tasks);
                    tasks.push(ScanTask::PushCond(CondFrame {
                        binds: g_binds,
                        prior_breaks: Vec::new(),
                        cond_bind: g_cond,
                        primed: g_primed,
                    }));
                    push_scan_expr(g, owner, in_until, tasks);
                    tasks.push(ScanTask::BeginHeadCond);
                } else {
                    push_scan_expr(arm.body, owner, in_until, tasks);
                }
            }
        }
        _ => {}
    }
    tasks.push(ScanTask::PushCond(head_frame));
    push_scan_expr(head, owner, in_until, tasks);
    tasks.push(ScanTask::BeginHeadCond);
}

fn extract_direct_cond_binding(
    arena: &AstArena,
    cond: ExprId,
    binding_index: &FastHashMap<SymId, u32>,
) -> Option<u32> {
    match arena.expr(cond)? {
        Expr::Name(sym) => binding_index.get(sym).copied(),
        Expr::Unary {
            op: UnaryOp::Not,
            operand,
        } => match arena.expr(*operand)? {
            Expr::Name(sym) => binding_index.get(sym).copied(),
            _ => None,
        },
        _ => None,
    }
}

fn record_name_read(
    ctx: &FlowScanCtx<'_>,
    sym: SymId,
    span: Span,
    owner: ReadOwner,
    _in_until: bool,
    out: &mut LoopFlowAnalysis,
) {
    if ctx.loop_name == Some(sym) {
        out.self_loop_reads.push(span);
        return;
    }
    let owner_node = match owner {
        ReadOwner::StepLocal(idx) => Some((idx, false)),
        ReadOwner::PrimedUpdate(Some(base)) => {
            out.primed_node_index.get(&base).copied().map(|i| (i, true))
        }
        _ => None,
    };
    if primed_base_name(ctx.interner, sym).is_some() {
        if matches!(owner, ReadOwner::WhileGuard) {
            out.illegal_primed_reads.push((sym, span));
            return;
        }
        if let Some(&dep_idx) = out.binding_index.get(&sym)
            && let Some((owner_idx, allow_self)) = owner_node
            && (allow_self || dep_idx != owner_idx)
            && let Some(b) = out.break_dag.bindings.get_mut(owner_idx as usize)
        {
            b.deps.push(dep_idx);
        }
        return;
    }
    if let Some(&dep_idx) = out.binding_index.get(&sym)
        && let Some((owner_idx, _)) = owner_node
        && dep_idx != owner_idx
        && let Some(b) = out.break_dag.bindings.get_mut(owner_idx as usize)
    {
        b.deps.push(dep_idx);
    }
    if ctx.gen_set.contains(&sym) {
        out.bare_gen_reads.push((sym, span));
        match owner {
            ReadOwner::WhileGuard => {
                out.while_guard_gen_reads.insert(sym);
            }
            ReadOwner::UntilGuard => {
                out.until_old_gen_reads.insert(sym);
                out.cross_step_old_reads.insert(sym);
            }
            ReadOwner::StepLocal(idx) => {
                if let Some(b) = out.break_dag.bindings.get_mut(idx as usize) {
                    b.reads_gen_or_frames = true;
                }
                out.cross_step_old_reads.insert(sym);
            }
            ReadOwner::PrimedUpdate(target_base) => {
                if target_base != Some(sym) {
                    out.cross_step_old_reads.insert(sym);
                }
            }
            ReadOwner::General => {
                out.cross_step_old_reads.insert(sym);
            }
        }
    }
}

fn collect_expr_binding_refs(
    arena: &AstArena,
    _interner: &Interner,
    root: ExprId,
    binding_index: &FastHashMap<SymId, u32>,
) -> (Vec<u32>, bool) {
    let mut binds = Vec::new();
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = arena.expr(eid) else {
            continue;
        };
        if let Expr::Name(sym) = expr {
            if let Some(&idx) = binding_index.get(sym) {
                binds.push(idx);
            }
        } else {
            push_expr_children(arena, expr, &mut stack);
        }
    }
    (binds, false)
}

fn push_expr_children_scan(
    arena: &AstArena,
    expr: &Expr,
    owner: ReadOwner,
    in_until: bool,
    tasks: &mut Vec<ScanTask>,
) {
    let mut kids = Vec::new();
    push_expr_children(arena, expr, &mut kids);
    for id in kids.into_iter().rev() {
        tasks.push(ScanTask::Expr {
            id,
            owner,
            in_until,
        });
    }
}

pub(super) fn record_cond_primed_deps(
    ctx: &FlowScanCtx<'_>,
    targets: &[BindTarget],
    cond_stack: &[CondFrame],
    out: &mut LoopFlowAnalysis,
) {
    if cond_stack.is_empty() {
        return;
    }
    for t in targets {
        if let BindTarget::Name(sym) = *t
            && let Some(base) = is_primed_name(ctx.interner, sym)
            && let Some(&oidx) = out.primed_node_index.get(&base)
            && let Some(node) = out.break_dag.bindings.get_mut(oidx as usize)
        {
            for fr in cond_stack {
                node.deps.extend(fr.binds.iter().copied());
            }
        }
    }
}

pub(super) fn classify_bind_owner(
    ctx: &FlowScanCtx<'_>,
    targets: &[BindTarget],
    top_level: bool,
    binding_index: &FastHashMap<SymId, u32>,
) -> ReadOwner {
    if let [BindTarget::Name(sym)] = targets {
        if let Some(base) = is_primed_name(ctx.interner, *sym) {
            return ReadOwner::PrimedUpdate(Some(base));
        }
        if primed_base_name(ctx.interner, *sym).is_some() {
            return ReadOwner::PrimedUpdate(None);
        }
        if top_level && let Some(&idx) = binding_index.get(sym) {
            return ReadOwner::StepLocal(idx);
        }
    }
    ReadOwner::General
}
