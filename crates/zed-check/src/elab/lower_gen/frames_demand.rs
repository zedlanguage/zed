//! Per-loop external `::frames` demand attribution and active self-lookback
//! depth analysis backing [`crate::elab::lower_gen_break`] and [`crate::elab::lower_gen_parse`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{AstArena, BindTarget, Expr, ExprId, Stmt};

use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::lower_gen_break::push_expr_children_for_scan;
use crate::elab::lower_gen_parse::ParsedLoopBody;
use crate::gen_check::GenLoopPlan;
use crate::gen_check::boundary_expr::{
    RelativeOffset, classify_relative_offset, extract_const_i64,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FramesDemandMode {
    pub(crate) root: ExprId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ExternalFramesDemand {
    None,
    Bounded(u64),
    Unbounded,
}

impl ExternalFramesDemand {
    #[must_use]
    pub(crate) fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unbounded, _) | (_, Self::Unbounded) => Self::Unbounded,
            (Self::Bounded(a), Self::Bounded(b)) => Self::Bounded(a.max(b)),
            (Self::Bounded(a), Self::None) | (Self::None, Self::Bounded(a)) => Self::Bounded(a),
            (Self::None, Self::None) => Self::None,
        }
    }
}

#[derive(Default)]
pub(crate) struct UnitFramesDemand {
    pub(crate) per_loop: FastHashMap<ExprId, ExternalFramesDemand>,
    pub(crate) inline_loop_calls: FastHashSet<ExprId>,
}

pub(crate) const fn expr_frames_demand_mode(
    _ast: &AstArena,
    _interner: &Interner,
    root: ExprId,
) -> FramesDemandMode {
    FramesDemandMode { root }
}

enum Walk {
    Enter(ExprId),
    PopLoop,
}

pub(crate) fn analyze_unit_frames_demand(ctx: &ZirLowerer<'_>, root: ExprId) -> UnitFramesDemand {
    let mut out = UnitFramesDemand::default();
    let len_sym = ctx.interner.get("len");
    let frames_sym = ctx.interner.get("frames");
    if len_sym.is_none() && frames_sym.is_none() {
        return out;
    }
    let bound_sym = ctx.interner.get("bound");
    let mut local_inits: FastHashMap<DefId, ExprId> = FastHashMap::default();
    collect_local_bind_inits(ctx, root, &mut local_inits);

    let mut active_loops: Vec<SymId> = Vec::new();
    let mut stack = vec![Walk::Enter(root)];
    let mut child_buf = Vec::new();
    let mut sym_scratch = Vec::new();
    let mut seen_scratch = FastHashSet::default();
    while let Some(item) = stack.pop() {
        let eid = match item {
            Walk::PopLoop => {
                let _ = active_loops.pop();
                continue;
            }
            Walk::Enter(e) => e,
        };
        let Some(expr) = ctx.ast.expr(eid) else {
            continue;
        };
        if step_demand_expr(
            ctx,
            eid,
            expr,
            (len_sym, frames_sym, bound_sym),
            &mut active_loops,
            &local_inits,
            &mut stack,
            &mut out,
        ) {
            continue;
        }
        child_buf.clear();
        sym_scratch.clear();
        seen_scratch.clear();
        push_expr_children_for_scan(
            ctx.ast,
            expr,
            &mut child_buf,
            &mut sym_scratch,
            &mut seen_scratch,
        );
        for c in child_buf.drain(..) {
            stack.push(Walk::Enter(c));
        }
    }
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-expression demand visitor updates active loop stack and facet demand table"
)]
fn step_demand_expr(
    ctx: &ZirLowerer<'_>,
    eid: ExprId,
    expr: &Expr,
    syms: (Option<SymId>, Option<SymId>, Option<SymId>),
    active_loops: &mut Vec<SymId>,
    local_inits: &FastHashMap<DefId, ExprId>,
    stack: &mut Vec<Walk>,
    out: &mut UnitFramesDemand,
) -> bool {
    let (len_sym, frames_sym, bound_sym) = syms;
    if let Expr::Loop { body, .. } = *expr {
        if let Some(sym) = ctx.typed.gen_loop_plan(eid).and_then(|p| p.loop_name) {
            active_loops.push(sym);
            stack.push(Walk::PopLoop);
        }
        stack.push(Walk::Enter(body));
        return true;
    }
    if let Expr::Index { receiver, index } = *expr
        && let Some(Expr::ReadFacet {
            receiver: rf_recv,
            facet,
        }) = ctx.ast.expr(receiver)
        && Some(*facet) == frames_sym
        && let Some(Expr::Name(sym)) = ctx.ast.expr(*rf_recv)
        && active_loops.contains(sym)
    {
        stack.push(Walk::Enter(index));
        return true;
    }
    if let Expr::WithFacet { base, facet, args } = expr
        && Some(*facet) == bound_sym
        && let Some(Expr::ReadFacet {
            receiver,
            facet: rf,
        }) = ctx.ast.expr(*base)
        && Some(*rf) == frames_sym
    {
        let k = args
            .first()
            .and_then(|a| a.value)
            .and_then(|v| extract_const_i64(ctx.ast, ctx.interner, v))
            .unwrap_or(0);
        let demand = if k > 0 {
            ExternalFramesDemand::Bounded(u64::try_from(k).unwrap_or(0))
        } else {
            ExternalFramesDemand::None
        };
        attribute_facet_target(ctx, *receiver, Some(demand), local_inits, out);
        stack.push(Walk::Enter(*receiver));
        for a in args {
            if let Some(v) = a.value {
                stack.push(Walk::Enter(v));
            }
        }
        return true;
    }
    if let Expr::ReadFacet { receiver, facet } = *expr {
        if Some(facet) == frames_sym {
            attribute_facet_target(
                ctx,
                receiver,
                Some(ExternalFramesDemand::Unbounded),
                local_inits,
                out,
            );
        } else if Some(facet) == len_sym {
            attribute_facet_target(ctx, receiver, None, local_inits, out);
        }
        stack.push(Walk::Enter(receiver));
        return true;
    }
    false
}

fn attribute_facet_target(
    ctx: &ZirLowerer<'_>,
    receiver: ExprId,
    frames_demand: Option<ExternalFramesDemand>,
    local_inits: &FastHashMap<DefId, ExprId>,
    out: &mut UnitFramesDemand,
) {
    let mut cur = receiver;
    let mut seen: FastHashSet<ExprId> = FastHashSet::default();
    while seen.insert(cur) {
        if ctx.typed.gen_loop_plan(cur).is_some() {
            if let Some(d) = frames_demand {
                let entry = out
                    .per_loop
                    .entry(cur)
                    .or_insert(ExternalFramesDemand::None);
                *entry = entry.join(d);
            }
            return;
        }
        match ctx.ast.expr(cur) {
            Some(Expr::Block {
                tail: Some(inner), ..
            }) => cur = *inner,
            Some(Expr::Name(_)) => {
                let Some(Resolution::Single(def_id)) = ctx.resolved.expr_resolution(cur) else {
                    return;
                };
                if let Some(&loop_eid) = ctx.typed.gen_table().loop_def_plans.get(def_id) {
                    cur = loop_eid;
                    continue;
                }
                if let Some(&init_e) = local_inits.get(def_id) {
                    cur = init_e;
                    continue;
                }
                if let Some(tb) = ctx.top_binds.get(def_id) {
                    cur = tb.value_expr;
                    continue;
                }
                return;
            }
            Some(Expr::Call { .. } | Expr::MethodCall { .. }) => {
                if let Some(callee_def) = ctx.typed.selected_call(cur)
                    && let Some(meta) = ctx.func_meta.get(&callee_def)
                    && let Some(loop_eid) = unwrap_tail_loop_expr(ctx.ast, meta.body_expr)
                {
                    out.inline_loop_calls.insert(cur);
                    if let Some(d) = frames_demand {
                        let entry = out
                            .per_loop
                            .entry(loop_eid)
                            .or_insert(ExternalFramesDemand::None);
                        *entry = entry.join(d);
                    }
                }
                return;
            }
            _ => return,
        }
    }
}

pub(crate) fn unwrap_tail_loop_expr(ast: &AstArena, mut eid: ExprId) -> Option<ExprId> {
    loop {
        match ast.expr(eid)? {
            Expr::Loop { .. } => return Some(eid),
            Expr::Block {
                stmts,
                tail: Some(inner),
            } if stmts
                .iter()
                .all(|&s| matches!(ast.stmt(s), Some(Stmt::Bind { .. }))) =>
            {
                eid = *inner;
            }
            _ => return None,
        }
    }
}

fn collect_local_bind_inits(
    ctx: &ZirLowerer<'_>,
    root: ExprId,
    out: &mut FastHashMap<DefId, ExprId>,
) {
    let mut stack = vec![root];
    let mut sym_scratch = Vec::new();
    let mut seen_scratch = FastHashSet::default();
    while let Some(eid) = stack.pop() {
        let Some(expr) = ctx.ast.expr(eid) else {
            continue;
        };
        if let Expr::Block { stmts, .. } = expr {
            for &sid in stmts {
                if let Some(Stmt::Bind { targets, value, .. }) = ctx.ast.stmt(sid)
                    && let [BindTarget::Name(sym)] = targets.as_slice()
                    && let Some(span) = ctx.ast.stmt_span(sid)
                    && let Some(&def_id) = ctx.binder_defs.get(&(*sym, span))
                {
                    out.insert(def_id, *value);
                }
            }
        }
        sym_scratch.clear();
        seen_scratch.clear();
        push_expr_children_for_scan(
            ctx.ast,
            expr,
            &mut stack,
            &mut sym_scratch,
            &mut seen_scratch,
        );
    }
}

pub(crate) fn analyze_self_lookbacks(
    ast: &AstArena,
    interner: &Interner,
    plan: &GenLoopPlan,
    gv_idx_map: &FastHashMap<SymId, usize>,
    out: &mut ParsedLoopBody,
) {
    let Some(loop_sym) = plan.loop_name else {
        return;
    };
    let summary = crate::gen_check::dot_loop::loop_summary(ast, interner, plan.expr);
    let field_parents = collect_field_parents(ast, plan.expr);
    for lb in &summary.frame_lookbacks {
        if lb.loop_name != Some(loop_sym) {
            continue;
        }
        let Some(idx_expr) = lb.index else {
            out.unbounded_self_frames = true;
            continue;
        };
        let target_gv = field_parents
            .get(&lb.expr)
            .and_then(|f| gv_idx_map.get(f).copied());
        match classify_relative_offset(ast, interner, idx_expr, plan.step_var) {
            RelativeOffset::NegativeLookback(k) => {
                let d = u32::try_from(k).unwrap_or(1);
                apply_lookback_depth(plan, out, target_gv, d, d);
            }
            RelativeOffset::Constant(c) if c < 0 => {
                let d = u32::try_from(c.unsigned_abs()).unwrap_or(1);
                apply_lookback_depth(plan, out, target_gv, d, 0);
            }
            _ => {
                out.unbounded_self_frames = true;
                for depth in &mut out.neg_depths {
                    *depth = (*depth).max(1);
                }
            }
        }
    }
}

fn apply_lookback_depth(
    plan: &GenLoopPlan,
    out: &mut ParsedLoopBody,
    target_gv: Option<usize>,
    neg_d: u32,
    ring_d: u32,
) {
    if let Some(gv_idx) = target_gv {
        out.neg_depths[gv_idx] = out.neg_depths[gv_idx].max(neg_d);
        out.ring_depths[gv_idx] = out.ring_depths[gv_idx].max(ring_d);
        return;
    }
    if plan.step_locals.iter().any(|s| !s.local) {
        out.unbounded_self_frames = true;
    }
    for (gv_idx, gv) in plan.gen_vars.iter().enumerate() {
        if !gv.local {
            out.neg_depths[gv_idx] = out.neg_depths[gv_idx].max(neg_d);
            out.ring_depths[gv_idx] = out.ring_depths[gv_idx].max(ring_d);
        }
    }
}

fn collect_field_parents(ast: &AstArena, loop_expr: ExprId) -> FastHashMap<ExprId, SymId> {
    let mut map = FastHashMap::default();
    let Some(Expr::Loop { body, .. }) = ast.expr(loop_expr) else {
        return map;
    };
    let mut stack = vec![*body];
    let mut sym_scratch = Vec::new();
    let mut seen_scratch = FastHashSet::default();
    while let Some(eid) = stack.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if let Expr::Field { receiver, field } | Expr::SafeField { receiver, field } = *expr {
            map.insert(receiver, field);
        }
        if !matches!(expr, Expr::Loop { .. } | Expr::Lambda { .. }) {
            sym_scratch.clear();
            seen_scratch.clear();
            push_expr_children_for_scan(ast, expr, &mut stack, &mut sym_scratch, &mut seen_scratch);
        }
    }
    map
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn frames_demand_merge_covers_bounded_max() {
        assert_eq!(
            ExternalFramesDemand::Bounded(2).join(ExternalFramesDemand::Bounded(5)),
            ExternalFramesDemand::Bounded(5)
        );
        assert_eq!(
            ExternalFramesDemand::Bounded(4).join(ExternalFramesDemand::Unbounded),
            ExternalFramesDemand::Unbounded
        );
        assert_eq!(
            ExternalFramesDemand::None.join(ExternalFramesDemand::Bounded(3)),
            ExternalFramesDemand::Bounded(3)
        );
        assert_eq!(
            ExternalFramesDemand::None.join(ExternalFramesDemand::None),
            ExternalFramesDemand::None
        );
    }
}
