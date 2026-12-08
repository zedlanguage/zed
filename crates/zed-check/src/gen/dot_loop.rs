//! Default-local / dot-exposed (`R9-04`) polarity fixups for loop syntax
//! summaries: generation variables are exposed only via `initial .x` (or a
//! top-level `.x' = ...;` on an `initial`-free `until` loop), step locals are
//! exposed per binding target, and every non-keyed generation variable
//! carries forward automatically on paths that leave `x'` unwritten.

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId, SymSet};
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DotBindMeta, ExprId, GenVarUpdateKind, LoopSyntaxSummary, Stmt,
    StmtId, analyze_loop_syntax,
};

use crate::block_check::dot_assign_active;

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
    let exposed = exposed_gen_vars(ast, summary);
    let mut hidden = SymSet::new();
    let mut hidden_order = Vec::new();
    for upd in &mut summary.gen_updates {
        let base = upd.base_sym.unwrap_or(upd.sym);
        upd.local = !exposed.contains(base);
    }
    for &gv in &summary.gen_vars {
        if !exposed.contains(gv) && hidden.insert(gv) {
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

/// Collects generation variables exposed via `initial .x` or a top-level
/// dot-exposed primed binding `.x' = ...;`.
fn exposed_gen_vars(ast: &AstArena, summary: &LoopSyntaxSummary) -> SymSet {
    let mut exposed = SymSet::new();
    for init in &summary.initials {
        for sym in ast.stmt_exposed_names(init.stmt) {
            exposed.insert(sym);
        }
    }
    for upd in &summary.gen_updates {
        if upd.top_level
            && upd.kind == GenVarUpdateKind::PrimedBind
            && let Some(sid) = upd.stmt
            && stmt_binds_exposed(ast, sid, upd.sym)
        {
            exposed.insert(upd.base_sym.unwrap_or(upd.sym));
        }
    }
    exposed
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
