//! Iterative resolver scheduling helpers for generation `loop`, `initial`,
//! and `IndexedDef` AST nodes.

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, BoundaryItem, ExprId, ForGen, IndexKey, InitTarget};

use crate::model::ScopeKind;
use crate::walk::Work;

pub(crate) fn push_for(
    gens: &[ForGen],
    guard: Option<ExprId>,
    body: ExprId,
    span: Span,
    work: &mut Vec<Work>,
) {
    work.push(Work::ExitScope);
    work.push(Work::Expr(body));
    if let Some(g) = guard {
        work.push(Work::Expr(g));
    }
    for clause in gens.iter().rev() {
        for b in clause.binders.iter().rev() {
            work.push(Work::BindLocal {
                target: *b,
                span: clause.span,
                must_read: false,
            });
        }
        work.push(Work::Expr(clause.iter));
    }
    work.push(Work::EnterScope {
        kind: ScopeKind::ForLoop,
        span,
    });
}

pub(crate) fn push_loop(step_var: Option<SymId>, body: ExprId, span: Span, work: &mut Vec<Work>) {
    work.push(Work::ExitScope);
    work.push(Work::Expr(body));
    if let Some(t) = step_var {
        work.push(Work::BindLocal {
            target: BindTarget::Name(t),
            span,
            must_read: false,
        });
    }
    work.push(Work::EnterScope {
        kind: ScopeKind::ForLoop,
        span,
    });
}

pub(crate) fn push_initial(target: &InitTarget, value: ExprId, span: Span, work: &mut Vec<Work>) {
    match target {
        InitTarget::Typed { name, ty } => {
            work.push(Work::BindLocal {
                target: BindTarget::Name(*name),
                span,
                must_read: false,
            });
            work.push(Work::Expr(value));
            work.push(Work::Type(*ty));
        }
        InitTarget::Names(names) => {
            for &name in names.iter().rev() {
                work.push(Work::BindLocal {
                    target: BindTarget::Name(name),
                    span,
                    must_read: false,
                });
            }
            work.push(Work::Expr(value));
        }
        InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
            push_scoped_index_body(keys, value, span, work);
        }
    }
}

pub(crate) fn push_indexed_def(
    name: SymId,
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    is_top: bool,
    span: Span,
    work: &mut Vec<Work>,
) {
    for b in boundaries.iter().rev() {
        push_scoped_index_body(&b.keys, b.value, b.span, work);
    }
    push_scoped_index_body(keys, value, span, work);
    if !is_top {
        work.push(Work::BindLocal {
            target: BindTarget::Name(name),
            span,
            must_read: false,
        });
    }
}

fn push_scoped_index_body(keys: &[IndexKey], value: ExprId, span: Span, work: &mut Vec<Work>) {
    work.push(Work::ExitScope);
    work.push(Work::Expr(value));
    for key in keys.iter().rev() {
        match *key {
            IndexKey::Bound {
                name,
                iter,
                span: kspan,
            } => {
                work.push(Work::BindLocal {
                    target: BindTarget::Name(name),
                    span: kspan,
                    must_read: false,
                });
                work.push(Work::Expr(iter));
            }
            IndexKey::Expr { expr, .. } => work.push(Work::Expr(expr)),
        }
    }
    work.push(Work::EnterScope {
        kind: ScopeKind::Block,
        span,
    });
}
