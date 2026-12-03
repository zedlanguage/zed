//! Loop body statement classification, exact source pre-order `break_idx`
//! level mapping, `O(1)` lookup indexing, exported binder collection, and
//! valid interned facet-bundle symbol selection backing
//! [`crate::elab::lower_gen`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Expr, ExprId, InitTarget, Stmt, StmtId, primed_base_name,
};
use zed_zir::{EdgeFact, ValueId, ZirType};

use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen_body::LoopLowerState;
use crate::env::TypedUnit;
use crate::gen_check::GenLoopPlan;

/// Returns the valid, pre-interned [`SymId`] used as the internal record field
/// slot carrying the loop facet bundle `(steps_executed: Int, retained_frames: Array(Frame))`.
///
/// Using an interned non-`len`/non-`frames` symbol pre-populated by `TypeEnv::new`
/// guarantees `encode_binary` / `decode_binary` / `encode_text` / `decode_text`
/// and `alpha_hash_module` round-trip with small dense symbol indices and zero
/// collision with user fields named `len` or `frames`.
#[must_use]
pub(crate) fn facet_bundle_sym(interner: &Interner) -> SymId {
    interner.get("emptyLevelDropped").unwrap_or(SymId(0))
}

pub(crate) struct InitStmtSpec {
    pub(crate) target: InitTarget,
    pub(crate) value: ExprId,
}

pub(crate) struct StepLocalStmt {
    pub(crate) slot: usize,
    pub(crate) name: SymId,
    pub(crate) value: ExprId,
    pub(crate) span: Span,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum PrimedUpdateKind {
    Direct(ExprId),
    CondTree(ExprId),
}

pub(crate) struct PrimedUpdateStmt {
    pub(crate) gv_idx: usize,
    pub(crate) primed_sym: SymId,
    pub(crate) kind: PrimedUpdateKind,
    pub(crate) span: Span,
}

/// Top-level break statement or conditional/match expression assigned to a
/// checkpoint barrier level.
#[derive(Clone, Copy, Debug)]
pub(crate) enum BreakEntry {
    Bare,
    Expr(ExprId),
}

pub(crate) struct ParsedLoopBody {
    pub(crate) init_stmts: Vec<InitStmtSpec>,
    pub(crate) while_conds: Vec<ExprId>,
    pub(crate) until_conds: Vec<ExprId>,
    pub(crate) step_local_stmts: Vec<StepLocalStmt>,
    pub(crate) step_local_by_slot: Vec<Option<usize>>,
    pub(crate) init_span_by_gv: Vec<Option<Span>>,
    pub(crate) primed_updates: Vec<PrimedUpdateStmt>,
    pub(crate) breaks_by_level: Vec<Vec<BreakEntry>>,
    pub(crate) break_stmt_levels: FastHashMap<StmtId, u32>,
}

pub(crate) fn parse_loop_body(
    ctx: &ZirLowerer<'_>,
    plan: &GenLoopPlan,
    body: ExprId,
) -> ParsedLoopBody {
    let gv_idx_map: FastHashMap<SymId, usize> = plan
        .gen_vars
        .iter()
        .enumerate()
        .map(|(i, g)| (g.name, i))
        .collect();
    let sl_idx_map: FastHashMap<SymId, usize> = plan
        .step_locals
        .iter()
        .enumerate()
        .map(|(i, s)| (s.name, i))
        .collect();
    let mut out = ParsedLoopBody {
        init_stmts: Vec::new(),
        while_conds: Vec::new(),
        until_conds: Vec::new(),
        step_local_stmts: Vec::new(),
        step_local_by_slot: vec![None; plan.step_locals.len()],
        init_span_by_gv: vec![None; plan.gen_vars.len()],
        primed_updates: Vec::new(),
        breaks_by_level: vec![Vec::new(); plan.checkpoints.checkpoints.len()],
        break_stmt_levels: FastHashMap::default(),
    };
    let Some(Expr::Block { stmts, .. }) = ctx.ast.expr(body) else {
        return out;
    };
    let mut break_idx = 0usize;
    for &sid in stmts {
        let Some(stmt) = ctx.ast.stmt(sid) else {
            continue;
        };
        let sspan = ctx.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        match stmt {
            Stmt::Initial { target, value, .. } => {
                record_init_spans(target, sspan, &gv_idx_map, &mut out.init_span_by_gv);
                out.init_stmts.push(InitStmtSpec {
                    target: target.clone(),
                    value: *value,
                });
            }
            Stmt::While(c) => out.while_conds.push(*c),
            Stmt::Until(c) => out.until_conds.push(*c),
            Stmt::Break => {
                let level = next_break_level(plan, &mut break_idx);
                out.break_stmt_levels.insert(sid, level);
                push_break_entry(&mut out.breaks_by_level, level, BreakEntry::Bare);
            }
            Stmt::Bind { targets, value, .. } => classify_loop_bind(
                ctx,
                &gv_idx_map,
                &sl_idx_map,
                targets,
                *value,
                sspan,
                &mut out,
            ),
            Stmt::Expr(e) => {
                scan_expr_breaks_and_updates(ctx, plan, &gv_idx_map, *e, &mut break_idx, &mut out)
            }
            _ => {}
        }
    }
    out
}

fn next_break_level(plan: &GenLoopPlan, break_idx: &mut usize) -> u32 {
    let level = plan
        .checkpoints
        .break_levels
        .get(*break_idx)
        .copied()
        .unwrap_or(1);
    *break_idx += 1;
    level
}

fn push_break_entry(buckets: &mut [Vec<BreakEntry>], level: u32, entry: BreakEntry) {
    if let Some(bucket) = level
        .checked_sub(1)
        .and_then(|i| buckets.get_mut(i as usize))
    {
        bucket.push(entry);
    }
}

fn record_init_spans(
    target: &InitTarget,
    span: Span,
    gv_idx_map: &FastHashMap<SymId, usize>,
    init_span_by_gv: &mut [Option<Span>],
) {
    match target {
        InitTarget::Typed { name, .. } => {
            if let Some(&idx) = gv_idx_map.get(name) {
                init_span_by_gv[idx] = Some(span);
            }
        }
        InitTarget::Names(names) => {
            for sym in names {
                if let Some(&idx) = gv_idx_map.get(sym) {
                    init_span_by_gv[idx] = Some(span);
                }
            }
        }
        InitTarget::Indexed { .. } | InitTarget::FrameBoundary { .. } => {}
    }
}

/// Iteratively collects `(name, span)` for top-level exported loop bindings and
/// primed generation-variable updates inside checked `Expr::Loop` bodies (`O(N)`).
pub(crate) fn collect_exported_loop_binders(
    ast: &AstArena,
    typed: &TypedUnit,
    interner: &Interner,
) -> FastHashSet<(SymId, Span)> {
    let mut exported = FastHashSet::default();
    let mut work: Vec<(ExprId, bool)> = Vec::new();
    for (eid, plan) in &typed.gen_table().loops {
        if plan.is_loop
            && let Some(Expr::Loop { body, .. }) = ast.expr(*eid)
        {
            work.push((*body, true));
        }
    }
    while let Some((cur, is_top)) = work.pop() {
        match ast.expr(cur) {
            Some(Expr::Block { stmts, tail }) => {
                for &sid in stmts {
                    let sspan = ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
                    match ast.stmt(sid) {
                        Some(Stmt::Bind { targets, local, .. }) => {
                            for target in targets {
                                if let BindTarget::Name(sym) = *target
                                    && ((is_top && !*local)
                                        || primed_base_name(interner, sym).is_some())
                                {
                                    let _ = exported.insert((sym, sspan));
                                }
                            }
                        }
                        Some(Stmt::Expr(e)) => work.push((*e, false)),
                        _ => {}
                    }
                }
                if let Some(t) = tail {
                    work.push((*t, false));
                }
            }
            Some(Expr::If {
                then_branch,
                else_branch,
                ..
            }) => {
                work.push((*then_branch, false));
                if let Some(eb) = else_branch {
                    work.push((*eb, false));
                }
            }
            Some(Expr::Match { arms, .. }) => {
                for arm in arms {
                    work.push((arm.body, false));
                }
            }
            _ => {}
        }
    }
    exported
}

fn classify_loop_bind(
    ctx: &ZirLowerer<'_>,
    gv_idx_map: &FastHashMap<SymId, usize>,
    sl_idx_map: &FastHashMap<SymId, usize>,
    targets: &[BindTarget],
    value: ExprId,
    span: Span,
    out: &mut ParsedLoopBody,
) {
    let [BindTarget::Name(sym)] = targets else {
        return;
    };
    if let Some(base_str) = primed_base_name(ctx.interner, *sym)
        && let Some(base_sym) = ctx.interner.get(base_str)
        && let Some(&gv_idx) = gv_idx_map.get(&base_sym)
    {
        out.primed_updates.push(PrimedUpdateStmt {
            gv_idx,
            primed_sym: *sym,
            kind: PrimedUpdateKind::Direct(value),
            span,
        });
        return;
    }
    if let Some(&slot) = sl_idx_map.get(sym) {
        let pos = out.step_local_stmts.len();
        out.step_local_by_slot[slot] = Some(pos);
        out.step_local_stmts.push(StepLocalStmt {
            slot,
            name: *sym,
            value,
            span,
        });
    }
}

enum PreOrderItem {
    Expr(ExprId),
    Stmt(StmtId),
}

/// Strictly iterative **exact source pre-order** scan of a conditional/match
/// statement expression, matching `analyze_loop_flow` (`flow.rs`) so every
/// `Stmt::Break` receives its exact `break_levels[break_idx]` and every primed
/// update inside nested `if`/`else`/`block`/`match` arms is recorded once.
fn scan_expr_breaks_and_updates(
    ctx: &ZirLowerer<'_>,
    plan: &GenLoopPlan,
    gv_idx_map: &FastHashMap<SymId, usize>,
    root: ExprId,
    break_idx: &mut usize,
    out: &mut ParsedLoopBody,
) {
    let mut levels_seen: FastHashSet<u32> = FastHashSet::default();
    let mut gvs_seen: FastHashSet<usize> = FastHashSet::default();
    let mut stack = vec![PreOrderItem::Expr(root)];
    while let Some(item) = stack.pop() {
        match item {
            PreOrderItem::Stmt(sid) => {
                let sspan = ctx.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
                match ctx.ast.stmt(sid) {
                    Some(Stmt::Break) => {
                        let level = next_break_level(plan, break_idx);
                        out.break_stmt_levels.insert(sid, level);
                        if levels_seen.insert(level) {
                            push_break_entry(
                                &mut out.breaks_by_level,
                                level,
                                BreakEntry::Expr(root),
                            );
                        }
                    }
                    Some(Stmt::Bind { targets, .. })
                        if let [BindTarget::Name(sym)] = targets.as_slice() =>
                    {
                        if let Some(base_str) = primed_base_name(ctx.interner, *sym)
                            && let Some(base_sym) = ctx.interner.get(base_str)
                            && let Some(&gv_idx) = gv_idx_map.get(&base_sym)
                            && gvs_seen.insert(gv_idx)
                        {
                            out.primed_updates.push(PrimedUpdateStmt {
                                gv_idx,
                                primed_sym: *sym,
                                kind: PrimedUpdateKind::CondTree(root),
                                span: sspan,
                            });
                        }
                    }
                    Some(Stmt::Expr(e)) => stack.push(PreOrderItem::Expr(*e)),
                    _ => {}
                }
            }
            PreOrderItem::Expr(cur) => match ctx.ast.expr(cur) {
                Some(Expr::Block { stmts, tail }) => {
                    if let Some(t) = tail {
                        stack.push(PreOrderItem::Expr(*t));
                    }
                    for &sid in stmts.iter().rev() {
                        stack.push(PreOrderItem::Stmt(sid));
                    }
                }
                Some(Expr::If {
                    then_branch,
                    else_branch,
                    ..
                }) => {
                    if let Some(eb) = else_branch {
                        stack.push(PreOrderItem::Expr(*eb));
                    }
                    stack.push(PreOrderItem::Expr(*then_branch));
                }
                Some(Expr::Match { arms, .. }) => {
                    for arm in arms.iter().rev() {
                        stack.push(PreOrderItem::Expr(arm.body));
                    }
                }
                _ => {}
            },
        }
    }
}

/// Builds an `O(1)`-type-size `ZirType::Array` edge fact over deduplicated
/// element types so `K` nested `Gamma` barriers never clone `O(G)`/`O(L)` tuples.
pub(crate) fn dedup_array_fact(tys: impl Iterator<Item = ZirType>) -> EdgeFact {
    let mut distinct: Vec<ZirType> = Vec::new();
    for ty in tys {
        if !distinct.contains(&ty) {
            distinct.push(ty);
        }
    }
    if distinct.is_empty() {
        return EdgeFact::typed(ZirType::Unit);
    }
    let elem = if distinct.len() == 1 {
        distinct.pop().unwrap_or(ZirType::Unknown)
    } else {
        ZirType::Union(distinct)
    };
    EdgeFact::typed(ZirType::Array(Box::new(elem)))
}

pub(crate) fn bind_loop_scope_vars(
    ctx: &mut ZirLowerer<'_>,
    st: &LoopLowerState,
    t_val: ValueId,
    gen_vals: &[ValueId],
) {
    if let Some(t_sym) = st.plan.step_var
        && let Some(&def_id) = ctx.binder_defs.get(&(t_sym, st.span))
    {
        ctx.bind_local(def_id, Some(t_sym), t_val);
    }
    for (idx, gv) in st.plan.gen_vars.iter().enumerate() {
        if let Some(span) = st.parsed.init_span_by_gv.get(idx).copied().flatten()
            && let Some(&def_id) = ctx.binder_defs.get(&(gv.name, span))
        {
            ctx.bind_local(def_id, Some(gv.name), gen_vals[idx]);
        }
    }
}
