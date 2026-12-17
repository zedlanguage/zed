//! Default-local / dot-exposed (`R9-04`) block-semantics helpers: transparent
//! `@annot` unwrapping, statement-position (unbound) Form 2 detection, and
//! iterative collection of dot-exposed binding spans across lifted
//! `if`/`match`/block/`loop`/`for` sub-trees, plus the once-per-unit passes
//! that run after effect inference and uniform-block verification.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Stmt, StmtId};
use zed_types::TypeId;

use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::{BlockForm, dot_assign_active};

/// Runs every `R9-04` unit-level pass (single-mutation lattice and unused
/// computed-value analysis) when the unit was parsed under `DotAssign` mode.
pub(super) fn run_unit_passes(env: &mut TypeEnv, inputs: &CheckInputs<'_>, top_decls: &[DeclId]) {
    crate::gen_check::single_write::check_unit_single_write(env, inputs, top_decls);
    super::unused_val::check_unit_unused_values(env, inputs, top_decls);
}

/// Strips `@annot` wrappers off `id` under `DotAssign` mode (identity otherwise).
pub(crate) fn unwrap_annotated(ast: &AstArena, mut id: ExprId) -> ExprId {
    if !dot_assign_active(ast) {
        return id;
    }
    while let Some(Expr::Annotated { expr, .. }) = ast.expr(id) {
        id = *expr;
    }
    id
}

/// Returns `true` iff statement `sid` (or its annotated declaration) binds at
/// least one dot-exposed target.
pub(super) fn stmt_any_exposed(ast: &AstArena, sid: StmtId) -> bool {
    if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
        let mut cur = *did;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
            cur = *decl;
        }
        return ast.decl_dot_meta(cur).is_some_and(|m| m.any_exposed());
    }
    ast.is_stmt_exposed(sid)
}

/// Returns the dot-exposed names bound directly by statement `sid`.
pub(super) fn stmt_exposed_syms(ast: &AstArena, sid: StmtId) -> Vec<SymId> {
    if let Some(Stmt::Decl(did)) = ast.stmt(sid) {
        let mut cur = *did;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
            cur = *decl;
        }
        let Some(meta) = ast.decl_dot_meta(cur) else {
            return Vec::new();
        };
        return match ast.decl(cur) {
            Some(Decl::Bind { targets, .. }) => targets
                .iter()
                .enumerate()
                .filter_map(|(i, t)| match *t {
                    zed_syntax::ast::BindTarget::Name(s) if meta.target_exposed(i) => Some(s),
                    _ => None,
                })
                .collect(),
            Some(Decl::IndexedDef { name, .. }) if meta.target_exposed(0) => vec![*name],
            Some(Decl::Push { .. }) if let Some((name, true)) = meta.ack_target => vec![name],
            _ => Vec::new(),
        };
    }
    ast.stmt_exposed_names(sid)
}

/// Iteratively collects spans of every dot-exposed binding statement inside
/// `root`, descending through Form 2 lifting positions (block tails, `if`
/// and `match` arms, `loop`/`for` bodies). When `only` is `Some`, keeps just
/// statements whose exposed names all lie in `only`.
pub(super) fn collect_exposed_binding_spans(
    env: &TypeEnv,
    ast: &AstArena,
    root: ExprId,
    only: Option<&FastHashSet<SymId>>,
) -> Vec<Span> {
    let mut out = Vec::new();
    let mut work = vec![root];
    while let Some(cur) = work.pop() {
        let cur = unwrap_annotated(ast, cur);
        match ast.expr(cur) {
            Some(Expr::Block { stmts, tail }) => {
                for &sid in stmts {
                    push_exposed_stmt_span(ast, sid, only, &mut out);
                }
                if let Some(t) = *tail
                    && matches!(
                        env.blocks.block_form(unwrap_annotated(ast, t)),
                        Some(BlockForm::ExposedRecord(_))
                    )
                {
                    work.push(t);
                }
            }
            Some(Expr::If {
                then_branch,
                else_branch,
                ..
            }) => {
                work.push(*then_branch);
                work.extend(*else_branch);
            }
            Some(Expr::Match { arms, .. }) => work.extend(arms.iter().map(|a| a.body)),
            Some(Expr::Loop { body, .. } | Expr::For { body, .. }) => work.push(*body),
            _ => {}
        }
    }
    out.sort_by_key(|s| (s.start, s.end));
    out.dedup();
    out
}

fn push_exposed_stmt_span(
    ast: &AstArena,
    sid: StmtId,
    only: Option<&FastHashSet<SymId>>,
    out: &mut Vec<Span>,
) {
    if !stmt_any_exposed(ast, sid) {
        return;
    }
    if let Some(set) = only
        && !stmt_exposed_syms(ast, sid).iter().all(|s| set.contains(s))
    {
        return;
    }
    out.extend(ast.stmt_span(sid));
}

/// Classifies a statement-position expression `e` that discards a Form 2
/// record (`{ .x = 1; };`, `if`/`match` trees, `loop`, or `for` with a Form 2
/// body), returning a short construct label when it does.
pub(super) fn unbound_stmt_construct(
    env: &TypeEnv,
    ast: &AstArena,
    e: ExprId,
) -> Option<&'static str> {
    let e = unwrap_annotated(ast, e);
    let exposes =
        |id: ExprId| matches!(env.blocks.block_form(id), Some(BlockForm::ExposedRecord(_)));
    let label = match ast.expr(e)? {
        Expr::Block { .. } => "statement-position block",
        Expr::If { .. } => "statement-position `if`",
        Expr::Match { .. } => "statement-position `match`",
        Expr::Loop { .. } => "statement-position `loop`",
        Expr::For { body, .. } => {
            let inner = unwrap_annotated(ast, *body);
            return (exposes(inner) || exposes(e)).then_some("statement-position `for`");
        }
        _ => return None,
    };
    exposes(e).then_some(label)
}

/// Reports (once per statement) a discarded statement-position Form 2
/// construct under `DotAssign` mode, returning `true` when `e` was one.
pub(super) fn report_unbound_stmt_expr(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    e: ExprId,
    sspan: Span,
) -> bool {
    if !dot_assign_active(inputs.ast) {
        return false;
    }
    let Some(ctx) = unbound_stmt_construct(env, inputs.ast, e) else {
        return false;
    };
    if env.blocks.dot_unbound_reported.insert(e) {
        let spans = collect_exposed_binding_spans(env, inputs.ast, e, None);
        let span = inputs.ast.expr_span(e).unwrap_or(sspan);
        super::dot_diags::emit_dot_exposed_unbound(env, inputs, &spans, span, ctx, true);
    }
    true
}

/// `{ .x = 1; return 0; }` / `if bad { .x = 1; break; }`: the exposed record of
/// an unconditionally diverging block can never be received (`R9-04`).
pub(super) fn report_diverging_exposed(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    spans: &[Span],
) -> TypeId {
    if env.blocks.dot_unbound_reported.insert(id) {
        let span = inputs.ast.expr_span(id).unwrap_or_else(Span::synthetic);
        let ctx = "diverging block";
        super::dot_diags::emit_dot_exposed_unbound(env, inputs, spans, span, ctx, false);
    }
    env.blocks.block_forms.insert(id, BlockForm::Empty);
    env.arena.never
}

/// Extracts the expression from a `Stmt::Expr(e)` or non-`@log`
/// `Stmt::Decl(Decl::Annotated { decl: Decl::Expr(e) })`, matching
/// `block_check/analyze.rs` and `unused_val/stmts.rs`.
pub(crate) fn stmt_non_log_expr(
    ast: &AstArena,
    interner: &zed_intern::Interner,
    sid: StmtId,
) -> Option<ExprId> {
    match ast.stmt(sid) {
        Some(Stmt::Expr(e)) => Some(*e),
        Some(Stmt::Decl(raw)) => {
            let mut did = *raw;
            while let Some(Decl::Annotated { annots, decl }) = ast.decl(did) {
                if annots
                    .iter()
                    .any(|a| interner.resolve(a.name) == Some("log"))
                {
                    return None;
                }
                did = *decl;
            }
            match ast.decl(did) {
                Some(Decl::Expr(e)) => Some(*e),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Extracts the direct expression evaluated by `sid` (`Stmt::Expr`,
/// `Stmt::Bind`, or `@annot`-wrapped `Decl::Expr`/`Decl::Bind`), used when
/// checking whether a block unconditionally diverges.
pub(super) fn stmt_direct_expr(ast: &AstArena, sid: StmtId) -> Option<ExprId> {
    match ast.stmt(sid) {
        Some(Stmt::Expr(sub) | Stmt::Bind { value: sub, .. }) => Some(*sub),
        Some(Stmt::Decl(did)) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
                cur = *decl;
            }
            match ast.decl(cur) {
                Some(Decl::Expr(sub) | Decl::Bind { value: sub, .. }) => Some(*sub),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Returns `true` iff `sid` exposes at least one non-primed block field under
/// the active syntax polarity (`Legacy` vs `DotAssign`), used by `prepass`.
pub(super) fn stmt_exposes_for_prepass(
    ast: &AstArena,
    interner: &zed_intern::Interner,
    sid: StmtId,
) -> bool {
    let has_non_primed = |ts: &[BindTarget]| {
        ts.iter().any(|t| {
            matches!(t, BindTarget::Name(s) if zed_syntax::ast::primed_base_name(interner, *s).is_none())
        })
    };
    if dot_assign_active(ast) {
        return stmt_any_exposed(ast, sid);
    }
    match ast.stmt(sid) {
        Some(Stmt::Bind {
            local: false,
            targets,
            ..
        }) => has_non_primed(targets),
        Some(Stmt::IndexedDef { .. }) => true,
        Some(Stmt::Decl(raw)) => {
            let mut did = *raw;
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
                did = *decl;
            }
            match ast.decl(did) {
                Some(Decl::Bind {
                    local: false,
                    targets,
                    ..
                }) => has_non_primed(targets),
                Some(Decl::IndexedDef { local: false, .. }) => true,
                _ => false,
            }
        }
        _ => false,
    }
}

pub(super) fn scan_indexed_def_decl(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    did: DeclId,
    local: bool,
    name: SymId,
    dspan: Span,
    scan: &mut super::analyze::BlockScan,
) {
    let is_local = if super::dot_assign_active(inputs.ast) {
        !inputs
            .ast
            .decl_dot_meta(did)
            .is_some_and(|m| m.target_exposed(0))
    } else {
        local
    };
    if is_local {
        scan.has_local_bind = true;
    } else {
        scan.exposed.push((
            name,
            dspan,
            super::analyze::lookup_local_binding_type(env, name, dspan),
            true,
        ));
    }
}

pub(super) fn scan_push_decl(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    did: DeclId,
    target_first: Option<SymId>,
    dspan: Span,
    scan: &mut super::analyze::BlockScan,
) {
    if super::dot_assign_active(inputs.ast) {
        match inputs.ast.decl_ack_target(did) {
            Some((sym, true)) => {
                scan.exposed.push((
                    sym,
                    dspan,
                    super::analyze::lookup_local_binding_type(env, sym, dspan),
                    true,
                ));
            }
            Some((_, false)) => scan.has_local_bind = true,
            None => {}
        }
    }
    scan.has_loop_or_stream_effect |= target_first
        .is_some_and(|s| zed_syntax::ast::primed_base_name(inputs.interner, s).is_some());
}
