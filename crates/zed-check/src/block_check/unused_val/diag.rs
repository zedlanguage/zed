//! Structured `W_UNUSED_VALUE` diagnostics and verified closed repair menus
//! (`design/03-05b §4.4(4)`).

#![forbid(unsafe_code)]

use zed_diag::{
    DiagDoc, RepairOption, RepairSafety, TextEdit, W_UNUSED_VALUE, repair_discard_unused_expr,
    repair_insert_leading_dot,
};
use zed_span::{BytePos, Span};

use crate::env::TypeEnv;
use crate::infer::CheckInputs;

use super::super::diags::{push_verified_repair, set_primary_label};
use super::{BinderKind, BinderRecord, ExprStmtRecord, RecordFieldMeta};

/// Emits `W_UNUSED_VALUE` with verified closed repairs for an unused local binder.
pub(super) fn emit_unused_binder(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    binder: &BinderRecord,
    loop_updates: Option<&(Vec<Span>, bool)>,
) {
    let name = inputs.interner.resolve(binder.sym).unwrap_or("?");
    let name_span = inputs
        .source
        .and_then(|src| locate_binder_name_span(src, binder, name));
    let primary_span = name_span.unwrap_or(binder.stmt_span);
    let kind_label = match binder.kind {
        BinderKind::PlainBind { .. }
        | BinderKind::TupleBind { .. }
        | BinderKind::RecordBind { .. } => "local binding",
        BinderKind::Initial { .. } => "loop state variable",
        BinderKind::IndexedDef => "local indexed family",
        BinderKind::LocalFn => "local function",
    };
    let mut diag = DiagDoc::warning(
        W_UNUSED_VALUE,
        primary_span,
        format!("unused {kind_label} `{name}` has no reachable consumer"),
    );
    set_primary_label(
        &mut diag,
        format!("computed value `{name}` is never read or exposed"),
    );
    if let Some(sp) = name_span {
        add_binder_repairs(&mut diag, inputs, binder, name, sp, loop_updates);
    } else if !binder.writes_external
        && binder.total_targets == 1
        && !matches!(binder.kind, BinderKind::Initial { .. })
    {
        let rm = RepairOption::single(
            binder.stmt_span,
            "",
            format!("remove unused {kind_label} `{name}`"),
        )
        .with_safety(RepairSafety::BehaviorPreserving);
        push_verified_repair(&mut diag, inputs.source, rm);
    }
    env.push_diag(diag);
}

fn add_binder_repairs(
    diag: &mut DiagDoc,
    inputs: &CheckInputs<'_>,
    binder: &BinderRecord,
    name: &str,
    name_span: Span,
    loop_updates: Option<&(Vec<Span>, bool)>,
) {
    let name_start = Span::new(name_span.file, name_span.start, name_span.start);
    let can_expose = !binder.block_has_bare_return && !matches!(binder.kind, BinderKind::LocalFn);
    if can_expose {
        let dot_opt = repair_insert_leading_dot(
            name_start,
            format!("expose `{name}` as a dot-prefixed block field `.{name}`"),
            RepairSafety::ApiChanging,
        );
        push_verified_repair(diag, inputs.source, dot_opt);
    }
    let has_dead_updates = loop_updates.is_some_and(|(spans, multi)| !spans.is_empty() || *multi);
    if !has_dead_updates {
        let rename_opt = match binder.kind {
            BinderKind::RecordBind { field } if !field.renamed => {
                let field_name = inputs.interner.resolve(field.field).unwrap_or(name);
                RepairOption::single(
                    name_span,
                    format!("{field_name}: _{name}"),
                    format!("rename unused binding `{name}` to `_{name}`"),
                )
                .with_safety(RepairSafety::BehaviorPreserving)
            }
            _ => RepairOption::single(
                name_start,
                "_",
                format!("prefix `{name}` with `_` to mark it intentionally unused"),
            )
            .with_safety(RepairSafety::BehaviorPreserving),
        };
        push_verified_repair(diag, inputs.source, rename_opt);
    }
    add_remove_or_discard_repair(diag, inputs, binder, name, name_span, loop_updates);
}

fn add_remove_or_discard_repair(
    diag: &mut DiagDoc,
    inputs: &CheckInputs<'_>,
    binder: &BinderRecord,
    name: &str,
    name_span: Span,
    loop_updates: Option<&(Vec<Span>, bool)>,
) {
    if binder.writes_external {
        return;
    }
    if binder.total_targets > 1 {
        let opt = match binder.kind {
            BinderKind::RecordBind { field } if !field.renamed => {
                let field_name = inputs.interner.resolve(field.field).unwrap_or(name);
                RepairOption::single(
                    name_span,
                    format!("{field_name}: _"),
                    format!("discard unused destructured field `{name}` with `_`"),
                )
                .with_safety(RepairSafety::BehaviorPreserving)
            }
            _ => RepairOption::single(
                name_span,
                "_",
                format!("discard unused destructured element `{name}` with `_`"),
            )
            .with_safety(RepairSafety::BehaviorPreserving),
        };
        push_verified_repair(diag, inputs.source, opt);
        return;
    }
    if let Some((upd_spans, has_multi)) = loop_updates {
        if *has_multi {
            return;
        }
        if !upd_spans.is_empty() {
            let mut edits = Vec::with_capacity(upd_spans.len() + 1);
            edits.push(TextEdit {
                span: binder.stmt_span,
                replacement: String::new(),
            });
            for &sp in upd_spans {
                edits.push(TextEdit {
                    span: sp,
                    replacement: String::new(),
                });
            }
            let opt = RepairOption::multi(
                format!("remove unused loop variable `{name}` and its updates"),
                edits,
            )
            .with_safety(RepairSafety::BehaviorPreserving);
            push_verified_repair(diag, inputs.source, opt);
            return;
        }
    }
    let rm = RepairOption::single(
        binder.stmt_span,
        "",
        format!("remove unused binding `{name}`"),
    )
    .with_safety(RepairSafety::BehaviorPreserving);
    push_verified_repair(diag, inputs.source, rm);
}

/// Emits `W_UNUSED_VALUE` with verified closed repairs for a discarded
/// semicolon-terminated non-`Empty` expression statement.
pub(super) fn emit_unused_expr_stmt(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    stmt: ExprStmtRecord,
) {
    let _ = stmt.expr_id;
    let mut diag = DiagDoc::warning(
        W_UNUSED_VALUE,
        stmt.expr_span,
        "computed expression statement value is unused",
    );
    set_primary_label(
        &mut diag,
        "this expression produces a non-`Empty` value that is discarded",
    );
    let expr_start = Span::new(
        stmt.expr_span.file,
        stmt.expr_span.start,
        stmt.expr_span.start,
    );
    push_verified_repair(
        &mut diag,
        inputs.source,
        repair_discard_unused_expr(expr_start),
    );
    if !stmt.writes_external {
        let rm = RepairOption::single(
            stmt.stmt_span,
            "",
            "remove unused pure expression statement",
        )
        .with_safety(RepairSafety::BehaviorPreserving);
        push_verified_repair(&mut diag, inputs.source, rm);
    }
    env.push_diag(diag);
}

/// Locates the exact byte span of `name` inside the LHS of `binder`.
fn locate_binder_name_span(src: &str, binder: &BinderRecord, name: &str) -> Option<Span> {
    match binder.kind {
        BinderKind::RecordBind { field } => locate_record_field_binder(src, field, name),
        BinderKind::PlainBind { target_idx } => {
            locate_nth_target(src, binder.decl_span, target_idx, name, false, false)
        }
        BinderKind::TupleBind { target_idx } => {
            locate_nth_target(src, binder.decl_span, target_idx, name, true, false)
        }
        BinderKind::Initial { target_idx } => {
            locate_nth_target(src, binder.decl_span, target_idx, name, false, true)
        }
        BinderKind::IndexedDef | BinderKind::LocalFn => {
            locate_leading_ident(src, binder.decl_span, name)
        }
    }
}

fn locate_record_field_binder(src: &str, field: RecordFieldMeta, name: &str) -> Option<Span> {
    let start = field.span.start.as_usize();
    let end = field.span.end.as_usize().min(src.len());
    let text = src.get(start..end)?;
    let search_start = if field.renamed {
        text.find(':').map_or(0, |colon| colon + 1)
    } else {
        0
    };
    let tail = text.get(search_start..)?;
    let trimmed_ws = tail.len() - tail.trim_start().len();
    let offset = search_start + trimmed_ws;
    let abs_start = start + offset;
    let abs_end = abs_start + name.len();
    if src.get(abs_start..abs_end) == Some(name) {
        Some(make_span(field.span.file, abs_start, abs_end))
    } else {
        None
    }
}

fn locate_leading_ident(src: &str, span: Span, name: &str) -> Option<Span> {
    let start = span.start.as_usize();
    let end = span.end.as_usize().min(src.len());
    let text = src.get(start..end)?;
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    let abs_start = start + i;
    let abs_end = abs_start + name.len();
    if src.get(abs_start..abs_end) == Some(name) {
        Some(make_span(span.file, abs_start, abs_end))
    } else {
        None
    }
}

fn locate_nth_target(
    src: &str,
    span: Span,
    target_idx: usize,
    name: &str,
    strip_parens: bool,
    strip_initial: bool,
) -> Option<Span> {
    let start = span.start.as_usize();
    let end = span.end.as_usize().min(src.len());
    let text = src.get(start..end)?;
    let bytes = text.as_bytes();
    let mut pos = 0;
    skip_ws(bytes, &mut pos);
    if strip_initial {
        pos += text.get(pos..)?.starts_with("initial").then_some(7)?;
        skip_ws(bytes, &mut pos);
    }
    if strip_parens && bytes.get(pos) == Some(&b'(') {
        pos += 1;
    }
    let mut cur_idx = 0usize;
    while pos < bytes.len() {
        skip_ws(bytes, &mut pos);
        if cur_idx == target_idx {
            let abs_start = start + pos;
            let abs_end = abs_start + name.len();
            return (src.get(abs_start..abs_end) == Some(name))
                .then(|| make_span(span.file, abs_start, abs_end));
        }
        while pos < bytes.len() && bytes[pos] != b',' && bytes[pos] != b'=' {
            pos += 1;
        }
        if bytes.get(pos) != Some(&b',') {
            return None;
        }
        pos += 1;
        cur_idx += 1;
    }
    None
}

fn skip_ws(bytes: &[u8], pos: &mut usize) {
    while *pos < bytes.len() && bytes[*pos].is_ascii_whitespace() {
        *pos += 1;
    }
}

fn make_span(file: zed_span::FileId, start: usize, end: usize) -> Span {
    let s = u32::try_from(start).unwrap_or(u32::MAX);
    let e = u32::try_from(end).unwrap_or(u32::MAX);
    Span::new(file, BytePos(s), BytePos(e))
}
