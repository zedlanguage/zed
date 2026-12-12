//! Default-local / dot-exposed (`R9-04`) polarity fixups for loop syntax
//! summaries: generation variables are exposed only via `initial .x` (or a
//! top-level `.x' = ...;` on an `initial`-free `until` loop), step locals are
//! exposed per binding target, and every non-keyed generation variable
//! carries forward automatically on paths that leave `x'` unwritten.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId, SymSet};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, DotBindMeta, Expr, ExprId, GenVarUpdateKind, InitTarget,
    LoopSyntaxSummary, Stmt, StmtId, analyze_loop_syntax,
};

use crate::block_check::dot_assign_active;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

/// Per-generation-variable dot exposure sets (`initial .x` vs top-level `.x' = ...;`).
pub(crate) struct LoopGenExposure {
    /// Base generation symbols exposed via `initial .x`.
    pub(crate) base_exposed: SymSet,
    /// Generation symbols declared by a keyed `initial self[k].x = ...;` boundary.
    pub(crate) frame_boundary: SymSet,
    /// Map from base generation symbol `x` to its dot-exposed primed symbol `x'` (`.x' = ...;`).
    pub(crate) primed_exposed: FastHashMap<SymId, SymId>,
}

/// Collects separate `initial .x` base exposures and top-level `.x' = ...;`
/// primed exposures for a `loop` summary.
#[must_use]
pub(crate) fn collect_loop_gen_exposure(
    ast: &AstArena,
    summary: &LoopSyntaxSummary,
) -> LoopGenExposure {
    let mut base_exposed = SymSet::new();
    let mut frame_boundary = SymSet::new();
    for init in &summary.initials {
        for sym in ast.stmt_exposed_names(init.stmt) {
            base_exposed.insert(sym);
        }
        if let Some(Stmt::Initial { target, .. }) = ast.stmt(init.stmt)
            && let InitTarget::FrameBoundary { field, .. } = target
        {
            frame_boundary.insert(*field);
        }
    }
    let mut primed_exposed = FastHashMap::default();
    for upd in &summary.gen_updates {
        if upd.top_level
            && upd.kind == GenVarUpdateKind::PrimedBind
            && let Some(sid) = upd.stmt
            && stmt_binds_exposed(ast, sid, upd.sym)
        {
            let base = upd.base_sym.unwrap_or(upd.sym);
            primed_exposed.entry(base).or_insert(upd.sym);
        }
    }
    LoopGenExposure {
        base_exposed,
        frame_boundary,
        primed_exposed,
    }
}

/// Analyzes `loop_expr` and, under [`zed_syntax::ast::SyntaxMode::DotAssign`],
/// rewrites `local` / `local_hidden` / `carry_forward` flags to default-local
/// polarity so every downstream checker and lowering pass sees one summary.
#[must_use]
pub(crate) fn loop_summary(
    ast: &AstArena,
    interner: &Interner,
    loop_expr: ExprId,
) -> LoopSyntaxSummary {
    let mut summary = analyze_loop_syntax(ast, interner, loop_expr);
    if dot_assign_active(ast) {
        apply_dot_assign_polarity(ast, &mut summary);
    }
    summary
}

fn apply_dot_assign_polarity(ast: &AstArena, summary: &mut LoopSyntaxSummary) {
    let exp = collect_loop_gen_exposure(ast, summary);
    let mut hidden = SymSet::new();
    let mut hidden_order = Vec::new();
    for upd in &mut summary.gen_updates {
        let base = upd.base_sym.unwrap_or(upd.sym);
        upd.local = !exp.base_exposed.contains(base) && !exp.primed_exposed.contains_key(&base);
    }
    for &gv in &summary.gen_vars {
        if !exp.base_exposed.contains(gv)
            && !exp.primed_exposed.contains_key(&gv)
            && hidden.insert(gv)
        {
            hidden_order.push(gv);
        }
    }
    for sl in &mut summary.step_locals {
        sl.local = !stmt_binds_exposed(ast, sl.stmt, sl.name);
        if sl.local && hidden.insert(sl.name) {
            hidden_order.push(sl.name);
        }
    }
    summary.local_hidden = hidden_order;
    for info in &mut summary.initials {
        if let Some(Stmt::Initial { target, .. }) = ast.stmt(info.stmt)
            && !target.is_keyed()
        {
            info.carry_forward = true;
        }
    }
}

/// Returns `true` iff statement `sid` binds `name` as a dot-exposed target.
pub(crate) fn stmt_binds_exposed(ast: &AstArena, sid: StmtId, name: SymId) -> bool {
    match ast.stmt(sid) {
        Some(Stmt::Bind { targets, .. }) => target_exposed(targets, ast.stmt_dot_meta(sid), name),
        Some(Stmt::Decl(did)) => {
            let mut cur = *did;
            while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
                cur = *decl;
            }
            match ast.decl(cur) {
                Some(Decl::Bind { targets, .. }) => {
                    target_exposed(targets, ast.decl_dot_meta(cur), name)
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn target_exposed(targets: &[BindTarget], meta: Option<&DotBindMeta>, name: SymId) -> bool {
    let Some(meta) = meta else {
        return false;
    };
    targets
        .iter()
        .enumerate()
        .any(|(i, t)| *t == BindTarget::Name(name) && meta.target_exposed(i))
}

pub(crate) fn ensure_top_loop_bindings_indexed(env: &mut TypeEnv, inputs: &CheckInputs<'_>) {
    if env.gen_plans.decl_loops_indexed {
        return;
    }
    env.gen_plans.decl_loops_indexed = true;
    for raw in 0..inputs.ast.decl_count() {
        let did = DeclId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(Decl::Bind { targets, value, .. }) = inputs.ast.decl(did)
            && let [BindTarget::Name(sym)] = targets.as_slice()
            && matches!(inputs.ast.expr(*value), Some(Expr::Loop { .. }))
        {
            env.gen_plans.loop_bindings.entry(*value).or_insert(*sym);
            if let Some(def_id) = inputs.resolved.decl_def(did) {
                env.gen_plans.loop_def_plans.entry(def_id).or_insert(*value);
            }
        }
    }
}

pub(crate) fn first_update_spans(summary: &LoopSyntaxSummary) -> FastHashMap<SymId, Span> {
    let mut spans = FastHashMap::default();
    for upd in &summary.gen_updates {
        if let Some(gv) = upd.base_sym {
            spans.entry(gv).or_insert(upd.span);
        }
    }
    spans
}
