//! Lexical resolution, alpha-normalized export hashing, and referenced-symbol
//! scanning helpers for calculus-register `Expr::Remap` (`as`/`into`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;
use zed_intern::StringInterner;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, RemapBinder, RemapClause};

use crate::export_hash::HashWork;
use crate::export_hash_refs::RefWork;
use crate::model::ScopeKind;
use crate::walk::Work;

fn binder_target(b: RemapBinder) -> BindTarget {
    match b.name {
        Some(sym) => BindTarget::Name(sym),
        None => BindTarget::Wild,
    }
}

/// Schedules lexical resolution of `Expr::Remap`: `source` and optional
/// `reducer` resolve in the enclosing scope; `key_binders` and `val_binder`
/// bind inside a fresh `ScopeKind::Lambda` child scope over `out_keys` and
/// `out_val`.
pub(crate) fn push_remap(r: &RemapClause, span: Span, work: &mut Vec<Work>) {
    if let Some(red) = r.reducer {
        work.push(Work::Expr(red));
    }
    work.push(Work::ExitScope);
    work.push(Work::Expr(r.out_val));
    for lv in r.out_keys.iter().rev() {
        work.push(Work::Expr(lv.expr));
    }
    work.push(Work::BindLocal {
        target: binder_target(r.val_binder),
        span: r.val_binder.span,
        must_read: false,
    });
    for b in r.key_binders.iter().rev() {
        work.push(Work::BindLocal {
            target: binder_target(*b),
            span: b.span,
            must_read: false,
        });
    }
    work.push(Work::EnterScope {
        kind: ScopeKind::Lambda,
        span,
    });
    work.push(Work::Expr(r.source));
}

/// Alpha-normalizes and hashes `Expr::Remap` into `h` via `HashWork`.
pub(crate) fn hash_remap_expr(
    r: &RemapClause,
    interner: &StringInterner,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    h.write_tag(0x5E);
    h.write_bool(r.input_tupled);
    h.write_bool(r.output_tupled);
    h.write_u64(u64::try_from(r.key_binders.len()).unwrap_or(u64::MAX));
    h.write_u64(u64::try_from(r.out_keys.len()).unwrap_or(u64::MAX));
    h.write_bool(r.reducer.is_some());
    for lv in &r.out_keys {
        h.write_bool(lv.label.is_some());
        if let Some(lbl) = lv.label {
            h.write_str(interner.resolve_or_empty(lbl));
        }
    }
    h.write_bool(r.val_label.is_some());
    if let Some(lbl) = r.val_label {
        h.write_str(interner.resolve_or_empty(lbl));
    }
    if let Some(red) = r.reducer {
        work.push(HashWork::Expr(red));
    }
    work.push(HashWork::PopScope);
    work.push(HashWork::Expr(r.out_val));
    for lv in r.out_keys.iter().rev() {
        work.push(HashWork::Expr(lv.expr));
    }
    if let Some(sym) = r.val_binder.name {
        work.push(HashWork::BindLocal(sym));
    }
    for b in r.key_binders.iter().rev() {
        if let Some(sym) = b.name {
            work.push(HashWork::BindLocal(sym));
        }
    }
    work.push(HashWork::PushScope);
    work.push(HashWork::Expr(r.source));
}

/// Schedules free-reference extraction for `Expr::Remap` while respecting
/// binder shadowing of `key_binders` and `val_binder`.
pub(crate) fn push_ref_remap(r: &RemapClause, work: &mut Vec<RefWork>) {
    if let Some(red) = r.reducer {
        work.push(RefWork::Expr(red));
    }
    work.push(RefWork::PopScope);
    work.push(RefWork::Expr(r.out_val));
    for lv in r.out_keys.iter().rev() {
        work.push(RefWork::Expr(lv.expr));
    }
    if let Some(sym) = r.val_binder.name {
        work.push(RefWork::Bind(sym));
    }
    for b in r.key_binders.iter().rev() {
        if let Some(sym) = b.name {
            work.push(RefWork::Bind(sym));
        }
    }
    work.push(RefWork::PushScope);
    work.push(RefWork::Expr(r.source));
}
