//! Iterative intra-step dataflow scanner for `loop` and `for` bodies.
//!
//! Builds [`BreakDagInput`], classifies old-variable reads (feeding retention
//! window inference), and collects step violations (`walk.x`, primed reads
//! outside `until`, and unprimed keyed pushes inside `loop`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, ExprId, LoopSyntaxSummary, Stmt, StmtId, is_primed_name,
    primed_base_name,
};

use crate::gen_check::checkpoint::{BindingNodeInput, BreakDagInput, BreakNodeInput};
use crate::gen_check::flow_expr::{
    classify_bind_owner, combine_owners, record_cond_primed_deps, scan_expr,
};
use crate::gen_check::retention::{push_indexed_scan, restore_block_aliases, seed_body_tasks};

/// Violation sites and dataflow facts extracted from one loop or `for` body.
#[derive(Clone, Debug, Default)]
pub struct LoopFlowAnalysis {
    /// Input graph for `O(b + v + e)` `U_k` checkpoint computation.
    pub break_dag: BreakDagInput,
    /// Map from top-level step-local `SymId` (and primed `x'` `SymId`) -> index in `break_dag.bindings`.
    pub binding_index: FastHashMap<SymId, u32>,
    /// Map from base generation variable `SymId` -> its primed DAG node index (`S + gv_idx`).
    pub primed_node_index: FastHashMap<SymId, u32>,
    /// Reads of the enclosing loop binding as a field or bare value (`walk.x`, `walk`).
    pub self_loop_reads: Vec<Span>,
    /// Reads of a primed identifier `x'` inside a pre-step `while` guard.
    pub illegal_primed_reads: Vec<(SymId, Span)>,
    /// Unprimed keyed pushes (`x[k] <- e`) inside a `loop` body.
    pub unprimed_loop_pushes: Vec<(SymId, Span)>,
    /// Generation variables read inside a `while` guard (implicit `-1` sentinel).
    pub while_guard_gen_reads: FastHashSet<SymId>,
    /// Generation variables read as bare `x` anywhere inside the step body.
    pub bare_gen_reads: Vec<(SymId, Span)>,
    /// Generation variables read by a statement OTHER than their own `x'` update
    /// (or read bare inside `until`), forcing retention window >= 1 instead of 0.
    pub cross_step_old_reads: FastHashSet<SymId>,
    /// Generation variables read via `until` as bare `x` (old frame `t - 1`).
    pub until_old_gen_reads: FastHashSet<SymId>,
    /// `O(1)` map from `walk::frames[idx]` index expression to the field accessed on it (if any).
    pub lookback_fields: FastHashMap<ExprId, SymId>,
    /// Flat pool backing [`ReadOwner::Multi`] slices for multi-target destructuring binds.
    pub(crate) owner_pool: Vec<ReadOwner>,
}

pub(crate) struct CondFrame {
    pub(crate) binds: Vec<u32>,
    pub(crate) prior_breaks: Vec<u32>,
    pub(crate) cond_bind: Option<u32>,
    pub(crate) primed: bool,
}

pub(crate) struct FlowScanCtx<'a> {
    pub(crate) arena: &'a AstArena,
    pub(crate) interner: &'a Interner,
    pub(crate) gen_set: &'a FastHashSet<SymId>,
    pub(crate) loop_name: Option<SymId>,
    pub(crate) is_loop: bool,
}

pub(crate) enum ScanTask {
    Stmt {
        id: StmtId,
        top_level: bool,
    },
    Expr {
        id: ExprId,
        owner: ReadOwner,
        in_until: bool,
    },
    BeginHeadCond,
    PushCond(CondFrame),
    PopCond,
    PushNested(ReadOwner),
    PopNested,
    PushBlockOwner(ReadOwner),
    PopBlockOwner,
    PopAliases(Vec<(SymId, Option<u32>)>),
    PushShadow(Vec<SymId>),
    PopShadow(Vec<SymId>),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum ReadOwner {
    StepLocal(u32),
    PrimedUpdate(Option<SymId>),
    Multi { start: u32, len: u16 },
    WhileGuard,
    UntilGuard,
    General,
}

/// Iteratively scans a loop or `for` body to construct [`LoopFlowAnalysis`].
#[must_use]
pub fn analyze_loop_flow(
    arena: &AstArena,
    interner: &Interner,
    summary: &LoopSyntaxSummary,
    body: ExprId,
    loop_name: Option<SymId>,
    is_loop: bool,
) -> LoopFlowAnalysis {
    let mut out = LoopFlowAnalysis::default();
    let gen_set: FastHashSet<SymId> = summary.gen_vars.iter().copied().collect();

    for (idx, sl) in summary.step_locals.iter().enumerate() {
        let u = u32::try_from(idx).unwrap_or(u32::MAX);
        out.binding_index.insert(sl.name, u);
        out.break_dag.bindings.push(BindingNodeInput {
            name: sl.name,
            stmt: sl.stmt,
            deps: Vec::new(),
            reads_gen_or_frames: false,
            reads_primed: false,
        });
    }
    let sl_base = summary.step_locals.len();
    for (gv_idx, &gv) in summary.gen_vars.iter().enumerate() {
        let u = u32::try_from(sl_base + gv_idx).unwrap_or(u32::MAX);
        out.primed_node_index.insert(gv, u);
        let psym = interner
            .resolve(gv)
            .and_then(|s| interner.get(&format!("{s}'")));
        if let Some(p) = psym {
            out.binding_index.insert(p, u);
        }
        out.break_dag.bindings.push(BindingNodeInput {
            name: psym.unwrap_or(gv),
            stmt: StmtId(u32::MAX),
            deps: Vec::new(),
            reads_gen_or_frames: true,
            reads_primed: false,
        });
    }

    let ctx = FlowScanCtx {
        arena,
        interner,
        gen_set: &gen_set,
        loop_name,
        is_loop,
    };
    scan_loop_body(&ctx, body, &mut out);
    out
}

fn scan_loop_body(ctx: &FlowScanCtx<'_>, body: ExprId, out: &mut LoopFlowAnalysis) {
    let mut tasks: Vec<ScanTask> = Vec::new();
    if !seed_body_tasks(ctx, body, &mut tasks) {
        return;
    }

    let mut cond_stack: Vec<CondFrame> = Vec::new();
    let mut cond_breaks_by_depth: Vec<Vec<u32>> = Vec::new();
    let mut head_cond_breaks: Vec<Vec<u32>> = Vec::new();
    let mut nested_owners: Vec<ReadOwner> = Vec::new();
    let mut block_owners: Vec<ReadOwner> = Vec::new();
    let mut shadowed: FastHashMap<SymId, u32> = FastHashMap::default();

    while let Some(task) = tasks.pop() {
        match task {
            ScanTask::BeginHeadCond => head_cond_breaks.push(Vec::new()),
            ScanTask::PushCond(mut frame) => {
                frame.prior_breaks = cond_breaks_by_depth.last().cloned().unwrap_or_default();
                if let Some(hb) = head_cond_breaks.pop() {
                    if let Some(parent_hb) = head_cond_breaks.last_mut() {
                        parent_hb.extend(hb.iter().copied());
                    }
                    frame.prior_breaks.extend(hb);
                }
                cond_stack.push(frame);
                cond_breaks_by_depth.push(Vec::new());
            }
            ScanTask::PopCond => {
                let _ = cond_stack.pop();
                let _ = cond_breaks_by_depth.pop();
            }
            ScanTask::PushNested(owner) => nested_owners.push(owner),
            ScanTask::PopNested => {
                let _ = nested_owners.pop();
            }
            ScanTask::PushBlockOwner(owner) => block_owners.push(owner),
            ScanTask::PopBlockOwner => {
                let _ = block_owners.pop();
            }
            ScanTask::PopAliases(saved) => restore_block_aliases(&mut out.binding_index, saved),
            ScanTask::PushShadow(names) => apply_shadow_delta(&mut shadowed, names, true),
            ScanTask::PopShadow(names) => apply_shadow_delta(&mut shadowed, names, false),
            ScanTask::Stmt { id, top_level } => scan_stmt(
                ctx,
                id,
                top_level,
                nested_owners.last().copied(),
                block_owners.last().copied(),
                &cond_stack,
                &mut cond_breaks_by_depth,
                &mut head_cond_breaks,
                &mut tasks,
                out,
            ),
            ScanTask::Expr {
                id,
                owner,
                in_until,
            } => scan_expr(
                ctx,
                id,
                owner,
                in_until,
                &shadowed,
                &cond_stack,
                &mut tasks,
                out,
            ),
        }
    }
}

fn apply_shadow_delta(shadowed: &mut FastHashMap<SymId, u32>, names: Vec<SymId>, add: bool) {
    for sym in names {
        if add {
            *shadowed.entry(sym).or_insert(0) += 1;
        } else if let Some(cnt) = shadowed.get_mut(&sym) {
            *cnt = cnt.saturating_sub(1);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative statement scanner threads nesting owner, condition stack, break depths, and worklist"
)]
fn scan_stmt(
    ctx: &FlowScanCtx<'_>,
    sid: StmtId,
    top_level: bool,
    nested_owner: Option<ReadOwner>,
    block_owner: Option<ReadOwner>,
    cond_stack: &[CondFrame],
    cond_breaks_by_depth: &mut [Vec<u32>],
    head_cond_breaks: &mut [Vec<u32>],
    tasks: &mut Vec<ScanTask>,
    out: &mut LoopFlowAnalysis,
) {
    let Some(stmt) = ctx.arena.stmt(sid) else {
        return;
    };
    let span = ctx.arena.stmt_span(sid).unwrap_or_else(Span::synthetic);
    let in_nested = nested_owner.is_some();
    let eff_outer = nested_owner.or(block_owner);
    match stmt {
        Stmt::Bind { targets, value, .. } => {
            record_cond_primed_deps(ctx, targets, cond_stack, out);
            record_multi_target_primed_stmt(ctx, sid, targets, top_level, out);
            let owner = resolve_stmt_owner(ctx, targets, top_level, nested_owner, block_owner, out);
            push_expr_task(*value, owner, false, tasks);
        }
        Stmt::Initial { value, .. } => {
            if let Some(owner) = nested_owner {
                push_expr_task(*value, owner, false, tasks);
            }
        }
        Stmt::Error => {}
        Stmt::Break if in_nested => {}
        Stmt::While(cond) => {
            let owner = nested_owner.unwrap_or(ReadOwner::WhileGuard);
            push_expr_task(*cond, owner, false, tasks);
        }
        Stmt::Until(cond) => {
            let owner = nested_owner.unwrap_or(ReadOwner::UntilGuard);
            push_expr_task(*cond, owner, !in_nested, tasks);
        }
        Stmt::Break => record_break_stmt(
            sid,
            span,
            cond_stack,
            cond_breaks_by_depth,
            head_cond_breaks,
            out,
        ),
        Stmt::Push { target, value } => {
            scan_push_stmt(ctx, target, *value, span, eff_outer, tasks, out);
        }
        Stmt::Emit { target, value } => match target {
            Some(t) => scan_push_stmt(ctx, t, *value, span, eff_outer, tasks, out),
            None => push_expr_task(
                *value,
                eff_outer.unwrap_or(ReadOwner::General),
                false,
                tasks,
            ),
        },
        Stmt::IndexedDef {
            name,
            keys,
            value,
            boundaries,
        } => {
            let target = [BindTarget::Name(*name)];
            let owner = resolve_stmt_owner(ctx, &target, top_level, nested_owner, block_owner, out);
            push_indexed_scan(keys, *value, boundaries, owner, tasks);
        }
        Stmt::Expr(e) => {
            push_expr_task(*e, eff_outer.unwrap_or(ReadOwner::General), false, tasks);
        }
        Stmt::Return(es) => {
            let owner = eff_outer.unwrap_or(ReadOwner::General);
            for &e in es.iter().rev() {
                push_expr_task(e, owner, false, tasks);
            }
        }
        Stmt::Decl(did) => scan_local_decl(
            ctx,
            sid,
            *did,
            top_level,
            nested_owner,
            block_owner,
            cond_stack,
            tasks,
            out,
        ),
    }
}

fn record_multi_target_primed_stmt(
    ctx: &FlowScanCtx<'_>,
    sid: StmtId,
    targets: &[BindTarget],
    top_level: bool,
    out: &mut LoopFlowAnalysis,
) {
    if !top_level || targets.len() <= 1 {
        return;
    }
    for t in targets {
        if let BindTarget::Name(sym) = *t
            && let Some(base) = is_primed_name(ctx.interner, sym)
            && let Some(&oidx) = out.primed_node_index.get(&base)
            && let Some(b) = out.break_dag.bindings.get_mut(oidx as usize)
        {
            b.stmt = sid;
        }
    }
}

fn resolve_stmt_owner(
    ctx: &FlowScanCtx<'_>,
    targets: &[BindTarget],
    top_level: bool,
    nested_owner: Option<ReadOwner>,
    block_owner: Option<ReadOwner>,
    out: &mut LoopFlowAnalysis,
) -> ReadOwner {
    if let Some(n) = nested_owner {
        return n;
    }
    let own = classify_bind_owner(ctx, targets, top_level, out);
    match (block_owner, own) {
        (Some(bo), ReadOwner::General) => bo,
        (Some(bo), other) => combine_owners(bo, other, out),
        (None, other) => other,
    }
}

fn push_expr_task(id: ExprId, owner: ReadOwner, in_until: bool, tasks: &mut Vec<ScanTask>) {
    tasks.push(ScanTask::Expr {
        id,
        owner,
        in_until,
    });
}

fn record_break_stmt(
    sid: StmtId,
    span: Span,
    cond_stack: &[CondFrame],
    cond_breaks_by_depth: &mut [Vec<u32>],
    head_cond_breaks: &mut [Vec<u32>],
    out: &mut LoopFlowAnalysis,
) {
    let b_idx = u32::try_from(out.break_dag.breaks.len()).unwrap_or(u32::MAX);
    let mut direct_reach_bindings = Vec::new();
    let mut direct_break_deps = Vec::new();
    let mut cond_bindings = Vec::new();
    let mut direct_reads_primed = false;
    for frame in cond_stack {
        direct_reach_bindings.extend(frame.binds.iter().copied());
        direct_break_deps.extend(frame.prior_breaks.iter().copied());
        if let Some(cb) = frame.cond_bind {
            cond_bindings.push(cb);
        }
        direct_reads_primed |= frame.primed;
    }
    direct_reach_bindings.sort_unstable();
    direct_reach_bindings.dedup();
    direct_break_deps.sort_unstable();
    direct_break_deps.dedup();
    cond_bindings.sort_unstable();
    cond_bindings.dedup();
    out.break_dag.breaks.push(BreakNodeInput {
        stmt: sid,
        span,
        direct_reach_bindings,
        direct_break_deps,
        cond_bindings,
        direct_reads_primed,
    });
    if let Some(bucket) = cond_breaks_by_depth.last_mut() {
        bucket.push(b_idx);
    }
    if let Some(hb) = head_cond_breaks.last_mut() {
        hb.push(b_idx);
    }
}

fn scan_push_stmt(
    ctx: &FlowScanCtx<'_>,
    target: &zed_syntax::ast::PushTarget,
    value: ExprId,
    span: Span,
    nested_owner: Option<ReadOwner>,
    tasks: &mut Vec<ScanTask>,
    out: &mut LoopFlowAnalysis,
) {
    let mut owner = nested_owner.unwrap_or(ReadOwner::General);
    if nested_owner.is_none() && target.path.len() == 1 && target.port.is_none() {
        let sym = target.path[0];
        if let Some(base) = is_primed_name(ctx.interner, sym) {
            owner = ReadOwner::PrimedUpdate(Some(base));
        } else if ctx.is_loop
            && !target.keys.is_empty()
            && primed_base_name(ctx.interner, sym).is_none()
        {
            out.unprimed_loop_pushes.push((sym, span));
        }
    }
    push_expr_task(value, owner, false, tasks);
    for &k in target.keys.iter().rev() {
        push_expr_task(k, owner, false, tasks);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "local decl scanner mirrors scan_stmt ownership and condition context"
)]
fn scan_local_decl(
    ctx: &FlowScanCtx<'_>,
    sid: StmtId,
    mut did: DeclId,
    top_level: bool,
    nested_owner: Option<ReadOwner>,
    block_owner: Option<ReadOwner>,
    cond_stack: &[CondFrame],
    tasks: &mut Vec<ScanTask>,
    out: &mut LoopFlowAnalysis,
) {
    while let Some(Decl::Annotated { decl, .. }) = ctx.arena.decl(did) {
        did = *decl;
    }
    let eff_outer = nested_owner.or(block_owner);
    match ctx.arena.decl(did) {
        Some(Decl::Bind { targets, value, .. }) => {
            record_cond_primed_deps(ctx, targets, cond_stack, out);
            record_multi_target_primed_stmt(ctx, sid, targets, top_level, out);
            let owner = resolve_stmt_owner(ctx, targets, top_level, nested_owner, block_owner, out);
            tasks.push(ScanTask::Expr {
                id: *value,
                owner,
                in_until: false,
            });
        }
        Some(Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) => {
            let target = [BindTarget::Name(*name)];
            let owner = resolve_stmt_owner(ctx, &target, top_level, nested_owner, block_owner, out);
            push_indexed_scan(keys, *value, boundaries, owner, tasks);
        }
        Some(Decl::Expr(e) | Decl::Push { value: e, .. }) => tasks.push(ScanTask::Expr {
            id: *e,
            owner: eff_outer.unwrap_or(ReadOwner::General),
            in_until: false,
        }),
        _ => {}
    }
}
