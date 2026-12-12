//! Expression scanning helpers backing [`super::flow::analyze_loop_flow`].

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Expr, ExprId, UnaryOp, is_primed_name, primed_base_name,
};

use crate::gen_check::boundary_expr::push_expr_children;
use crate::gen_check::checkpoint::BRANCH_ALIAS_STMT;
use crate::gen_check::flow::{CondFrame, FlowScanCtx, LoopFlowAnalysis, ReadOwner, ScanTask};
use crate::gen_check::loop_init::collect_inner_loop_shadows;
use crate::gen_check::retention::{collect_pat_bound_syms, scan_block_expr};

#[expect(
    clippy::too_many_arguments,
    reason = "iterative expr scanner threads owner, until-flag, shadows, enclosing cond stack, and worklist"
)]
pub(crate) fn scan_expr(
    ctx: &FlowScanCtx<'_>,
    eid: ExprId,
    owner: ReadOwner,
    in_until: bool,
    shadowed: &FastHashMap<SymId, u32>,
    cond_stack: &[CondFrame],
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
            mark_owner_reads_frames(owner, out);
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
            scan_block_expr(ctx, stmts, *tail, owner, in_until, tasks, out);
        }
        Expr::If { .. } | Expr::Match { .. } => {
            scan_branch_expr(ctx, expr, owner, in_until, shadowed, tasks, out);
        }
        Expr::For { gens, guard, body } => {
            scan_for_expr(gens, *guard, *body, owner, in_until, tasks);
        }
        Expr::MutMethodCall { receiver, .. }
            if !matches!(owner, ReadOwner::WhileGuard | ReadOwner::UntilGuard)
                && let Some(root) = zed_syntax::ast::extract_mut_root_var(ctx.arena, *receiver)
                && ctx.gen_set.contains(&root)
                && shadowed.get(&root).copied().unwrap_or(0) == 0 =>
        {
            if let Some(&pidx) = out.primed_node_index.get(&root)
                && let Some(b) = out.break_dag.bindings.get_mut(pidx as usize)
            {
                for frame in cond_stack {
                    b.deps.extend(frame.binds.iter().copied());
                }
            }
            let mut_owner = combine_owners(owner, ReadOwner::PrimedUpdate(Some(root)), out);
            push_expr_children_scan(ctx.arena, expr, mut_owner, in_until, tasks);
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
    shadowed: &FastHashMap<SymId, u32>,
    tasks: &mut Vec<ScanTask>,
    out: &LoopFlowAnalysis,
) {
    let head = match expr {
        Expr::If { cond, .. } => *cond,
        Expr::Match { scrutinee, .. } => *scrutinee,
        _ => return,
    };
    let head_frame = build_cond_frame(ctx.arena, head, &out.binding_index, shadowed, &[]);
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
                let pnames = collect_pat_bound_syms(ctx.arena, ctx.interner, arm.pat);
                if !pnames.is_empty() {
                    tasks.push(ScanTask::PopShadow(pnames.clone()));
                }
                if let Some(g) = arm.guard {
                    let g_frame =
                        build_cond_frame(ctx.arena, g, &out.binding_index, shadowed, &pnames);
                    tasks.push(ScanTask::PopCond);
                    push_scan_expr(arm.body, owner, in_until, tasks);
                    tasks.push(ScanTask::PushCond(g_frame));
                    push_scan_expr(g, owner, in_until, tasks);
                    tasks.push(ScanTask::BeginHeadCond);
                } else {
                    push_scan_expr(arm.body, owner, in_until, tasks);
                }
                if !pnames.is_empty() {
                    tasks.push(ScanTask::PushShadow(pnames));
                }
            }
        }
        _ => {}
    }
    tasks.push(ScanTask::PushCond(head_frame));
    push_scan_expr(head, owner, in_until, tasks);
    tasks.push(ScanTask::BeginHeadCond);
}

fn build_cond_frame(
    arena: &AstArena,
    head: ExprId,
    binding_index: &FastHashMap<SymId, u32>,
    shadowed: &FastHashMap<SymId, u32>,
    extra: &[SymId],
) -> CondFrame {
    let mut binds = Vec::new();
    let mut stack = vec![head];
    while let Some(eid) = stack.pop() {
        let Some(expr) = arena.expr(eid) else {
            continue;
        };
        if let Expr::Name(sym) = expr {
            if !is_sym_shadowed(*sym, shadowed, extra)
                && let Some(&idx) = binding_index.get(sym)
            {
                binds.push(idx);
            }
        } else {
            push_expr_children(arena, expr, &mut stack);
        }
    }
    let cond_bind = extract_direct_cond_binding(arena, head, binding_index, shadowed, extra);
    CondFrame {
        binds,
        prior_breaks: Vec::new(),
        cond_bind,
        primed: false,
    }
}

fn is_sym_shadowed(sym: SymId, shadowed: &FastHashMap<SymId, u32>, extra: &[SymId]) -> bool {
    shadowed.get(&sym).copied().unwrap_or(0) > 0 || extra.binary_search(&sym).is_ok()
}

fn extract_direct_cond_binding(
    arena: &AstArena,
    cond: ExprId,
    binding_index: &FastHashMap<SymId, u32>,
    shadowed: &FastHashMap<SymId, u32>,
    extra: &[SymId],
) -> Option<u32> {
    let sym = match arena.expr(cond)? {
        Expr::Name(s) => *s,
        Expr::Unary {
            op: UnaryOp::Not,
            operand,
        } => match arena.expr(*operand)? {
            Expr::Name(s) => *s,
            _ => return None,
        },
        _ => return None,
    };
    (!is_sym_shadowed(sym, shadowed, extra))
        .then(|| binding_index.get(&sym).copied())
        .flatten()
}

fn mark_owner_reads_frames(owner: ReadOwner, out: &mut LoopFlowAnalysis) {
    match owner {
        ReadOwner::StepLocal(idx) => {
            if let Some(b) = out.break_dag.bindings.get_mut(idx as usize) {
                b.reads_gen_or_frames = true;
            }
        }
        ReadOwner::Multi { start, len } => {
            let s = start as usize;
            let e = s + usize::from(len);
            for i in s..e {
                if let Some(&ReadOwner::StepLocal(idx)) = out.owner_pool.get(i)
                    && let Some(b) = out.break_dag.bindings.get_mut(idx as usize)
                {
                    b.reads_gen_or_frames = true;
                }
            }
        }
        _ => {}
    }
}

fn record_name_read(
    ctx: &FlowScanCtx<'_>,
    sym: SymId,
    span: Span,
    owner: ReadOwner,
    in_until: bool,
    out: &mut LoopFlowAnalysis,
) {
    if let ReadOwner::Multi { start, len } = owner {
        let s = start as usize;
        let e = s + usize::from(len);
        for i in s..e {
            if let Some(&sub) = out.owner_pool.get(i) {
                record_single_name_read(ctx, sym, span, sub, in_until, out);
            }
        }
        return;
    }
    record_single_name_read(ctx, sym, span, owner, in_until, out);
}

fn record_single_name_read(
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
            ReadOwner::General | ReadOwner::Multi { .. } => {
                out.cross_step_old_reads.insert(sym);
            }
        }
    }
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
    out: &mut LoopFlowAnalysis,
) -> ReadOwner {
    let mut owners: Vec<ReadOwner> = Vec::with_capacity(targets.len());
    for t in targets {
        let BindTarget::Name(sym) = *t else { continue };
        if let Some(base) = is_primed_name(ctx.interner, sym) {
            owners.push(ReadOwner::PrimedUpdate(Some(base)));
        } else if primed_base_name(ctx.interner, sym).is_some() {
            owners.push(ReadOwner::PrimedUpdate(None));
        } else if let Some(&idx) = out.binding_index.get(&sym)
            && (top_level
                || out
                    .break_dag
                    .bindings
                    .get(idx as usize)
                    .is_some_and(|b| b.stmt == BRANCH_ALIAS_STMT))
        {
            owners.push(ReadOwner::StepLocal(idx));
        }
    }
    match owners.as_slice() {
        [] => ReadOwner::General,
        [single] => *single,
        _ => intern_multi_owners(&owners, out),
    }
}

pub(super) fn combine_owners(a: ReadOwner, b: ReadOwner, out: &mut LoopFlowAnalysis) -> ReadOwner {
    let mut flat = Vec::new();
    push_flat_owner(a, &out.owner_pool, &mut flat);
    push_flat_owner(b, &out.owner_pool, &mut flat);
    intern_multi_owners(&flat, out)
}

fn push_flat_owner(o: ReadOwner, pool: &[ReadOwner], dst: &mut Vec<ReadOwner>) {
    match o {
        ReadOwner::General => {}
        ReadOwner::Multi { start, len } => {
            let s = start as usize;
            let e = s + usize::from(len);
            if let Some(slice) = pool.get(s..e) {
                dst.extend_from_slice(slice);
            }
        }
        other => dst.push(other),
    }
}

fn intern_multi_owners(owners: &[ReadOwner], out: &mut LoopFlowAnalysis) -> ReadOwner {
    let start = u32::try_from(out.owner_pool.len()).unwrap_or(u32::MAX);
    let len = u16::try_from(owners.len()).unwrap_or(u16::MAX);
    out.owner_pool
        .extend_from_slice(&owners[..usize::from(len)]);
    ReadOwner::Multi { start, len }
}
