//! Loop body statement classification, negative-boundary `initial` expansion,
//! per-variable internal lookback depth analysis, exact source pre-order
//! `break_idx` level mapping, and `O(1)` lookup indexing backing
//! [`crate::elab::lower_gen`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{
    BindTarget, Decl, Expr, ExprId, IndexKey, InitTarget, Stmt, StmtId, primed_base_name,
};
use zed_zir::{EdgeFact, ZirType};

use crate::elab::block_elab::is_loop_push_target;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen::frames_demand::analyze_self_lookbacks;
use crate::gen_check::GenLoopPlan;
use crate::gen_check::boundary_expr::extract_index_key_const_interval;

#[derive(Clone, Debug)]
pub(crate) enum InitTargetKind {
    UnkeyedNames(Vec<SymId>),
    NegPoint { gv_idx: usize, neg_step: i64 },
}

#[derive(Clone, Debug)]
pub(crate) struct InitEvalSpec {
    pub(crate) kind: InitTargetKind,
    pub(crate) bound_var: Option<(SymId, Span, i64)>,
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
    pub(crate) init_specs: Vec<InitEvalSpec>,
    pub(crate) while_conds: Vec<ExprId>,
    pub(crate) until_conds: Vec<ExprId>,
    pub(crate) step_local_stmts: Vec<StepLocalStmt>,
    pub(crate) step_local_by_slot: Vec<Option<usize>>,
    pub(crate) init_span_by_gv: Vec<Option<Span>>,
    pub(crate) primed_updates: Vec<PrimedUpdateStmt>,
    pub(crate) breaks_by_level: Vec<Vec<BreakEntry>>,
    pub(crate) break_stmt_levels: FastHashMap<StmtId, u32>,
    pub(crate) neg_depths: Vec<u32>,
    pub(crate) ring_depths: Vec<u32>,
    pub(crate) unbounded_self_frames: bool,
    pub(crate) bare_expr: Option<ExprId>,
    pub(crate) effect_exprs: Vec<ExprId>,
}

pub(crate) fn parse_loop_body(
    ctx: &ZirLowerer<'_>,
    plan: &GenLoopPlan,
    body: ExprId,
) -> ParsedLoopBody {
    parse_loop_body_ast(ctx.ast, ctx.interner, plan, body)
}

pub(crate) fn parse_loop_body_ast(
    ast: &zed_syntax::ast::AstArena,
    interner: &Interner,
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
    let gv_len = plan.gen_vars.len();
    let mut out = ParsedLoopBody {
        init_specs: Vec::new(),
        while_conds: Vec::new(),
        until_conds: Vec::new(),
        step_local_stmts: Vec::new(),
        step_local_by_slot: vec![None; plan.step_locals.len()],
        init_span_by_gv: vec![None; gv_len],
        primed_updates: Vec::new(),
        breaks_by_level: vec![Vec::new(); plan.checkpoints.checkpoints.len()],
        break_stmt_levels: FastHashMap::default(),
        neg_depths: vec![0; gv_len],
        ring_depths: vec![0; gv_len],
        unbounded_self_frames: false,
        bare_expr: None,
        effect_exprs: Vec::new(),
    };
    let Some(Expr::Block { stmts, tail }) = ast.expr(body) else {
        return out;
    };
    let mut break_idx = 0usize;
    for &sid in stmts {
        step_parse_loop_stmt(
            ast,
            interner,
            plan,
            sid,
            &gv_idx_map,
            &sl_idx_map,
            &mut break_idx,
            &mut out,
        );
    }
    if let Some(t) = *tail {
        scan_loop_expr_effect(
            ast,
            interner,
            plan,
            &gv_idx_map,
            t,
            &mut break_idx,
            &mut out,
        );
    }
    analyze_self_lookbacks(ast, interner, plan, &gv_idx_map, &mut out);
    out
}

fn scan_loop_expr_effect(
    ast: &zed_syntax::ast::AstArena,
    interner: &Interner,
    plan: &GenLoopPlan,
    gv_idx_map: &FastHashMap<SymId, usize>,
    eid: ExprId,
    break_idx: &mut usize,
    out: &mut ParsedLoopBody,
) {
    let b_before = out.break_stmt_levels.len();
    let u_before = out.primed_updates.len();
    scan_expr_breaks_and_updates(ast, interner, plan, gv_idx_map, eid, break_idx, out);
    if out.break_stmt_levels.len() == b_before && out.primed_updates.len() == u_before {
        out.effect_exprs.push(eid);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "loop statement parser classifies initial, guard, break, bind, decl, and conditional expression statements"
)]
fn step_parse_loop_stmt(
    ast: &zed_syntax::ast::AstArena,
    interner: &Interner,
    plan: &GenLoopPlan,
    sid: StmtId,
    gv_idx_map: &FastHashMap<SymId, usize>,
    sl_idx_map: &FastHashMap<SymId, usize>,
    break_idx: &mut usize,
    out: &mut ParsedLoopBody,
) {
    let Some(stmt) = ast.stmt(sid) else {
        return;
    };
    let sspan = ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    match stmt {
        Stmt::Initial { target, value, .. } => {
            expand_initial_stmt(ast, interner, target, *value, sspan, gv_idx_map, out);
        }
        Stmt::While(c) => out.while_conds.push(*c),
        Stmt::Until(c) => out.until_conds.push(*c),
        Stmt::Break => {
            let level = next_break_level(plan, break_idx);
            out.break_stmt_levels.insert(sid, level);
            push_break_entry(&mut out.breaks_by_level, level, BreakEntry::Bare);
        }
        Stmt::Bind { targets, value, .. } => classify_loop_bind(
            interner, gv_idx_map, sl_idx_map, targets, *value, sspan, out,
        ),
        Stmt::Expr(e) => {
            scan_loop_expr_effect(ast, interner, plan, gv_idx_map, *e, break_idx, out);
        }
        Stmt::Push { target, value } if is_loop_push_target(interner, target) => {
            out.effect_exprs.push(*value);
        }
        Stmt::Decl(raw_did) => {
            let did = crate::elab::unwrap_annotated(ast, *raw_did);
            match ast.decl(did) {
                Some(Decl::Bind { targets, value, .. }) => {
                    let dspan = ast.decl_span(did).unwrap_or(sspan);
                    classify_loop_bind(
                        interner, gv_idx_map, sl_idx_map, targets, *value, dspan, out,
                    );
                }
                Some(Decl::Expr(e)) => {
                    scan_loop_expr_effect(ast, interner, plan, gv_idx_map, *e, break_idx, out);
                }
                Some(Decl::Push { target, value }) if is_loop_push_target(interner, target) => {
                    out.effect_exprs.push(*value);
                }
                _ => {}
            }
        }
        _ => {}
    }
}

fn expand_initial_stmt(
    ast: &zed_syntax::ast::AstArena,
    interner: &Interner,
    target: &InitTarget,
    value: ExprId,
    span: Span,
    gv_idx_map: &FastHashMap<SymId, usize>,
    out: &mut ParsedLoopBody,
) {
    match target {
        InitTarget::Typed { name, .. } => {
            if let Some(&idx) = gv_idx_map.get(name) {
                out.init_span_by_gv[idx] = Some(span);
            }
            out.init_specs.push(InitEvalSpec {
                kind: InitTargetKind::UnkeyedNames(vec![*name]),
                bound_var: None,
                value,
            });
        }
        InitTarget::Names(names) => {
            for sym in names {
                if let Some(&idx) = gv_idx_map.get(sym) {
                    out.init_span_by_gv[idx] = Some(span);
                }
            }
            out.init_specs.push(InitEvalSpec {
                kind: InitTargetKind::UnkeyedNames(names.clone()),
                bound_var: None,
                value,
            });
        }
        InitTarget::FrameBoundary { keys, field, .. } => {
            if let Some(&idx) = gv_idx_map.get(field) {
                out.init_span_by_gv[idx].get_or_insert(span);
            }
            expand_neg_boundary(ast, interner, *field, keys, value, gv_idx_map, out);
        }
        InitTarget::Indexed { name, keys } => {
            if let Some(&idx) = gv_idx_map.get(name) {
                out.init_span_by_gv[idx].get_or_insert(span);
            }
            expand_neg_boundary(ast, interner, *name, keys, value, gv_idx_map, out);
        }
    }
}

fn expand_neg_boundary(
    ast: &zed_syntax::ast::AstArena,
    interner: &Interner,
    var_sym: SymId,
    keys: &[IndexKey],
    value: ExprId,
    gv_idx_map: &FastHashMap<SymId, usize>,
    out: &mut ParsedLoopBody,
) {
    let (Some(&gv_idx), [key]) = (gv_idx_map.get(&var_sym), keys) else {
        return;
    };
    let Some((lo, hi)) = extract_index_key_const_interval(ast, interner, *key)
        .filter(|&(lo, hi)| lo <= hi && hi < 0)
    else {
        return;
    };
    let need = u32::try_from(lo.unsigned_abs()).unwrap_or(u32::MAX);
    out.neg_depths[gv_idx] = out.neg_depths[gv_idx].max(need);
    match *key {
        IndexKey::Expr { .. } => {
            out.init_specs.push(InitEvalSpec {
                kind: InitTargetKind::NegPoint {
                    gv_idx,
                    neg_step: lo,
                },
                bound_var: None,
                value,
            });
        }
        IndexKey::Bound {
            name, span: bspan, ..
        } => {
            for neg_step in lo..=hi {
                out.init_specs.push(InitEvalSpec {
                    kind: InitTargetKind::NegPoint { gv_idx, neg_step },
                    bound_var: Some((name, bspan, neg_step)),
                    value,
                });
            }
        }
    }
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

fn classify_loop_bind(
    interner: &Interner,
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
    if let Some(base_str) = primed_base_name(interner, *sym)
        && let Some(base_sym) = interner.get(base_str)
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
    ast: &zed_syntax::ast::AstArena,
    interner: &Interner,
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
                let sspan = ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
                match ast.stmt(sid) {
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
                        if let Some(base_str) = primed_base_name(interner, *sym)
                            && let Some(base_sym) = interner.get(base_str)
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
            PreOrderItem::Expr(cur) => match ast.expr(cur) {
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

pub(crate) use crate::elab::block_elab::zloop::bind_loop_scope_vars;
