//! Non-escaping block-read analysis, nested-index matching, and immutable
//! upper-bound endpoint equality backing [`super::indexed_dense_plan`].

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Decl, DisplayExpr, Expr, ExprId, Stmt, StmtId};
use zed_zir::{
    ThetaGenVarSpec, ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaRetentionSpec,
    ThetaStepCountSpec, ThetaStopKind, ThetaStopSpec, ThetaWavefrontSpec, ZirType,
    validate_theta_plan,
};

use crate::elab::block_elab::form2_record_fields;
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::reach_walk::push_indexed_def_exprs;
use crate::elab::unwrap_annotated;
use crate::gen_check::boundary_expr::{extract_const_i64, push_expr_children};
use crate::gen_check::{IndexedDefKey, IndexedDefPlan};

/// Loop-invariant upper-bound endpoint specification for one bounded family axis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HiSpec {
    Const(i64),
    Def { def: DefId, offset: i64 },
}

/// Tests whether `expr` statically equals `spec` (same constant or same immutable `DefId`).
#[must_use]
pub(crate) fn expr_matches_hi(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    expr: ExprId,
    spec: HiSpec,
) -> bool {
    match spec {
        HiSpec::Const(c) => extract_const_i64(ast, interner, expr) == Some(c),
        HiSpec::Def { def, offset: 0 } => {
            matches!(ast.expr(expr), Some(Expr::Name(_)))
                && resolved.expr_resolution(expr) == Some(&Resolution::Single(def))
        }
        HiSpec::Def { def, offset } => {
            let Some(Expr::Binary { op, lhs, rhs }) = ast.expr(expr) else {
                return false;
            };
            let matches_lhs = matches!(ast.expr(*lhs), Some(Expr::Name(_)))
                && resolved.expr_resolution(*lhs) == Some(&Resolution::Single(def));
            match (op, extract_const_i64(ast, interner, *rhs)) {
                (BinOp::Add, Some(k)) if matches_lhs => k == offset,
                (BinOp::Sub, Some(k)) if matches_lhs => k.checked_neg() == Some(offset),
                _ => false,
            }
        }
    }
}

/// Scans `block_expr` after `def_id`'s defining statement, returning all full
/// `dims`-indexed reads if `def_id` never escapes and has no later piecewise piece.
pub(crate) fn scan_block_family_reads(
    ctx: &ZirLowerer<'_>,
    block_expr: ExprId,
    def_id: DefId,
    name: SymId,
    dims: usize,
) -> Option<Vec<Vec<ExprId>>> {
    if form2_record_fields(ctx.typed, block_expr).is_some_and(|fs| fs.contains(&name)) {
        return None;
    }
    let Some(Expr::Block { stmts, tail }) = ctx.ast.expr(block_expr) else {
        return None;
    };
    let def_pos = stmts
        .iter()
        .position(|&sid| stmt_defines_def(ctx, sid, def_id))?;
    let mut reads = Vec::new();
    let mut work: Vec<ExprId> = Vec::new();
    for &sid in &stmts[def_pos + 1..] {
        if stmt_defines_family_name(ctx.ast, sid, name) {
            return None;
        }
        if !push_stmt_scan_exprs(ctx, def_id, sid, &mut work) {
            return None;
        }
    }
    if let Some(t) = *tail {
        work.push(t);
    }
    scan_exprs_for_reads(ctx, def_id, name, dims, &mut work, &mut reads)?;
    Some(reads)
}

/// Returns `true` iff every reference to `def_id` inside `root` is a full `dims`-indexed read.
pub(crate) fn all_expr_refs_full_index(
    ctx: &ZirLowerer<'_>,
    def_id: DefId,
    name: SymId,
    dims: usize,
    root: ExprId,
) -> bool {
    let mut work = vec![root];
    let mut reads = Vec::new();
    scan_exprs_for_reads(ctx, def_id, name, dims, &mut work, &mut reads).is_some()
}

/// Collects all full `dims`-indexed reads of `def_id` inside `root` (`None` on any non-index use).
pub(crate) fn collect_def_index_reads(
    ctx: &ZirLowerer<'_>,
    def_id: DefId,
    dims: usize,
    root: ExprId,
    out: &mut Vec<Vec<ExprId>>,
) -> Option<()> {
    let mut work = vec![root];
    let name = ctx.resolved.def(def_id).map_or(SymId(0), |i| i.name);
    scan_exprs_for_reads(ctx, def_id, name, dims, &mut work, out)
}

/// Returns `true` if `root` contains any reference resolving to `def_id`.
pub(crate) fn expr_mentions_def(ctx: &ZirLowerer<'_>, def_id: DefId, root: ExprId) -> bool {
    let mut work = vec![root];
    while let Some(eid) = work.pop() {
        let Some(expr) = ctx.ast.expr(eid) else {
            continue;
        };
        if matches!(expr, Expr::Name(_))
            && ctx.resolved.expr_resolution(eid) == Some(&Resolution::Single(def_id))
        {
            return true;
        }
        push_all_expr_kids(ctx.ast, expr, &mut work);
    }
    false
}

/// Matches a `dims`-level nested `Expr::Index` whose base resolves to `def_id`.
pub(crate) fn match_def_nested_index(
    ctx: &ZirLowerer<'_>,
    eid: ExprId,
    def_id: DefId,
    dims: usize,
) -> Option<Vec<ExprId>> {
    let mut rev_idxs = Vec::with_capacity(dims);
    let mut cur = eid;
    for _ in 0..dims {
        let Expr::Index { receiver, index } = ctx.ast.expr(cur)? else {
            return None;
        };
        rev_idxs.push(*index);
        cur = *receiver;
    }
    if matches!(ctx.ast.expr(cur), Some(Expr::Name(_)))
        && ctx.resolved.expr_resolution(cur) == Some(&Resolution::Single(def_id))
    {
        rev_idxs.reverse();
        Some(rev_idxs)
    } else {
        None
    }
}

fn stmt_defines_def(ctx: &ZirLowerer<'_>, sid: StmtId, def_id: DefId) -> bool {
    let sp = ctx.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
    match ctx.ast.stmt(sid) {
        Some(Stmt::IndexedDef { name, .. }) => ctx.binder_defs.get(&(*name, sp)) == Some(&def_id),
        Some(Stmt::Decl(raw)) => {
            let did = unwrap_annotated(ctx.ast, *raw);
            ctx.resolved.decl_def(did) == Some(def_id)
        }
        _ => false,
    }
}

fn stmt_defines_family_name(ast: &AstArena, sid: StmtId, name: SymId) -> bool {
    match ast.stmt(sid) {
        Some(Stmt::IndexedDef { name: n, .. }) => *n == name,
        Some(Stmt::Decl(raw)) => {
            let did = unwrap_annotated(ast, *raw);
            matches!(ast.decl(did), Some(Decl::IndexedDef { name: n, .. }) if *n == name)
        }
        _ => false,
    }
}

fn scan_exprs_for_reads(
    ctx: &ZirLowerer<'_>,
    def_id: DefId,
    name: SymId,
    dims: usize,
    work: &mut Vec<ExprId>,
    reads: &mut Vec<Vec<ExprId>>,
) -> Option<()> {
    while let Some(eid) = work.pop() {
        let Some(expr) = ctx.ast.expr(eid) else {
            continue;
        };
        if let Some(idxs) = match_def_nested_index(ctx, eid, def_id, dims) {
            work.extend(idxs.iter().copied());
            reads.push(idxs);
            continue;
        }
        match expr {
            Expr::Name(_)
                if ctx.resolved.expr_resolution(eid) == Some(&Resolution::Single(def_id)) =>
            {
                return None;
            }
            Expr::Lambda { body, .. } if expr_mentions_def(ctx, def_id, *body) => return None,
            Expr::Lambda { .. } => {}
            Expr::Record(fs) => {
                for f in fs {
                    if let Some(v) = f.value {
                        work.push(v);
                    } else if f.name == name {
                        return None;
                    }
                }
            }
            Expr::Call { callee: r, args }
            | Expr::MethodCall {
                receiver: r, args, ..
            }
            | Expr::MutMethodCall {
                receiver: r, args, ..
            }
            | Expr::WithFacet { base: r, args, .. } => {
                work.push(*r);
                for a in args {
                    if let Some(v) = a.value {
                        work.push(v);
                    } else if a.label == Some(name) {
                        return None;
                    }
                }
            }
            Expr::Block { stmts, tail } => {
                work.extend(*tail);
                for &sid in stmts {
                    if !push_stmt_scan_exprs(ctx, def_id, sid, work) {
                        return None;
                    }
                }
            }
            _ => push_all_expr_kids(ctx.ast, expr, work),
        }
    }
    Some(())
}

fn push_stmt_scan_exprs(
    ctx: &ZirLowerer<'_>,
    def_id: DefId,
    sid: StmtId,
    work: &mut Vec<ExprId>,
) -> bool {
    if let Some(Stmt::Decl(raw)) = ctx.ast.stmt(sid) {
        let did = unwrap_annotated(ctx.ast, *raw);
        if let Some(Decl::Function { body, .. }) = ctx.ast.decl(did) {
            return !expr_mentions_def(ctx, def_id, *body);
        }
    }
    push_single_stmt_kids(ctx.ast, sid, work);
    true
}

fn push_all_expr_kids(ast: &AstArena, expr: &Expr, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::Loop { body, .. } | Expr::Lambda { body, .. } => stack.push(*body),
        Expr::Annotated { expr: e, .. } | Expr::Without { base: e, .. } => stack.push(*e),
        Expr::ParBool { operands, .. } | Expr::Display(DisplayExpr::Set(operands)) => {
            stack.extend(operands.iter().copied());
        }
        Expr::Block { stmts, tail } => {
            stack.extend(*tail);
            for &sid in stmts {
                push_single_stmt_kids(ast, sid, stack);
            }
        }
        _ => push_expr_children(ast, expr, stack),
    }
}

fn push_single_stmt_kids(ast: &AstArena, sid: StmtId, stack: &mut Vec<ExprId>) {
    match ast.stmt(sid) {
        Some(
            Stmt::Emit { value, .. }
            | Stmt::Bind { value, .. }
            | Stmt::While(value)
            | Stmt::Until(value)
            | Stmt::Expr(value)
            | Stmt::Initial { value, .. },
        ) => stack.push(*value),
        Some(Stmt::Push { target, value }) => {
            stack.push(*value);
            stack.extend(target.keys.iter().copied());
        }
        Some(Stmt::Return(es)) => stack.extend(es.iter().copied()),
        Some(Stmt::IndexedDef {
            keys,
            value,
            boundaries,
            ..
        }) => push_indexed_def_exprs(keys, *value, boundaries, stack),
        Some(Stmt::Decl(raw)) => {
            let did = unwrap_annotated(ast, *raw);
            match ast.decl(did) {
                Some(
                    Decl::Bind { value, .. }
                    | Decl::Expr(value)
                    | Decl::Push { value, .. }
                    | Decl::Function { body: value, .. },
                ) => stack.push(*value),
                Some(Decl::IndexedDef {
                    keys,
                    value,
                    boundaries,
                    ..
                }) => push_indexed_def_exprs(keys, *value, boundaries, stack),
                _ => {}
            }
        }
        _ => {}
    }
}

/// Attaches a validated [`ThetaLoopPlan`] (carrying certified [`ThetaWavefrontSpec`]
/// from `IndexedDefPlan::wavefront` and [`ThetaRetentionSpec`]) to `ctx.builder`.
#[expect(
    clippy::too_many_arguments,
    reason = "family theta-plan attacher threads ctx, plan key, name, state type, retention, lag, exact length, and span"
)]
pub(super) fn attach_family_theta_plan(
    ctx: &mut ZirLowerer<'_>,
    plan_key: IndexedDefKey,
    name: SymId,
    state_ty: ZirType,
    retention: ThetaRetentionSpec,
    outer_max_lag: u32,
    exact_outer_len: Option<u64>,
    span: Span,
) {
    let Some(id_plan) = ctx.typed.indexed_def_plan(plan_key) else {
        return;
    };
    let has_deps = id_plan
        .wavefront
        .as_ref()
        .is_some_and(|w| !w.dependence_vectors.is_empty());
    let kind = if has_deps || outer_max_lag >= 1 {
        ThetaLoopKind::GenLoop
    } else {
        ThetaLoopKind::ForParallelFam
    };
    let step_count = exact_outer_len.map_or(
        ThetaStepCountSpec::PresburgerSymbolic {
            min_steps: 0,
            has_upper_bound: true,
        },
        ThetaStepCountSpec::ExactConst,
    );
    let gv = ThetaGenVarSpec {
        slot: 0,
        ty: state_ty,
        local: false,
        carry_forward: false,
        max_lookback: outer_max_lag,
        retention,
        may_carry_skipped_sentinel: false,
        debug_name: Some(name),
    };
    let stops = vec![ThetaStopSpec {
        kind: ThetaStopKind::WhileBefore,
        is_presburger: true,
        can_bubble_atom: false,
        reads_primed: false,
    }];
    let mut theta_plan = ThetaLoopPlan::new(
        kind,
        vec![gv],
        Vec::new(),
        stops,
        Vec::new(),
        step_count,
        None,
        ThetaKeyOnlySplit::default(),
        true,
        Some(name),
        span,
        ctx.interner,
    );
    if let Some(wf) = &id_plan.wavefront {
        theta_plan = theta_plan.with_wavefront(
            ThetaWavefrontSpec {
                normal: wf.normal.clone(),
                dependence_vectors: wf.dependence_vectors.clone(),
            },
            ctx.interner,
        );
    }
    if validate_theta_plan(&theta_plan).is_ok() {
        ctx.builder.attach_theta_plan(theta_plan);
    }
}

/// Attaches the certified wavefront [`ThetaLoopPlan`] on the fallback `Map` path
/// when a 2D+ family carries a certified hyperplane schedule (`W5`).
pub(super) fn attach_fallback_wavefront_plan(
    ctx: &mut ZirLowerer<'_>,
    plan_key: IndexedDefKey,
    name: SymId,
    map_ty: ZirType,
    span: Span,
) {
    let Some(id_plan) = ctx.typed.indexed_def_plan(plan_key) else {
        return;
    };
    if id_plan.wavefront.is_none() {
        return;
    }
    let outer_lag = max_axis0_lag_from_plan(id_plan);
    attach_family_theta_plan(
        ctx,
        plan_key,
        name,
        map_ty,
        ThetaRetentionSpec::FullHistory,
        outer_lag,
        None,
        span,
    );
}

fn max_axis0_lag_from_plan(plan: &IndexedDefPlan) -> u32 {
    plan.wavefront.as_ref().map_or(0, |wf| {
        wf.dependence_vectors
            .iter()
            .filter_map(|v| v.first().copied())
            .filter(|&d| d > 0)
            .map(|d| u32::try_from(d).unwrap_or(1))
            .max()
            .unwrap_or(0)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_span::FileId;
    use zed_syntax::{SyntaxMode, parse_module_with_mode};

    #[test]
    fn push_expr_and_stmt_kids_covers_block_push_return_and_decl_arms() {
        let mut interner = Interner::new();
        let src = "\
main(log: OutPort(str)) -> int {
  b = {
    x = 1;
    a[i in 0..=1] = i;
    log <- \"hi\";
    local type Pair = (int, int);
    local helper(v: int) -> int = v + 1;
    local k = 2;
    local g[i in 0..=1] = i + k;
    _ = loop t { while t < 1; break; };
    return helper(x) + a[0] + g[0];
  };
  p = true &&& false;
  if p then b else 0
}\n";
        let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
        let mut stack = Vec::new();
        for expr in (0..parsed.arena.expr_count())
            .filter_map(|raw| parsed.arena.expr(ExprId(u32::try_from(raw).unwrap_or(0))))
        {
            push_all_expr_kids(&parsed.arena, expr, &mut stack);
        }
        for raw in 0..parsed.arena.stmt_count() {
            let sid = StmtId(u32::try_from(raw).unwrap_or(0));
            push_single_stmt_kids(&parsed.arena, sid, &mut stack);
        }
        assert!(!stack.is_empty());
    }
}
