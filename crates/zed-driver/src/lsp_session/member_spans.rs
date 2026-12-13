//! [`zed_check::MemberResTable`]-backed span indexing for `LspWorkspaceSession`
//! (`hover` and `goto-definition` on `p.x` and `p.len()`).

#![forbid(unsafe_code)]

use zed_check::MemberResolution;
use zed_intern::SymId;
use zed_resolve::DefKind;
use zed_span::{BytePos, SourceFile};
use zed_syntax::ast::{AstArena, Expr, ExprId};

use crate::pipeline::CompiledUnit;
use crate::unit_link_ufcs::find_member_ident_span;

use super::features::SpanFactEntry;

/// Appends [`zed_check::MemberResTable`]-backed field and method/UFCS span entries
/// to `entries` so `hover` and `goto_definition` on `p.x` and `p.len()` resolve
/// straight to the target struct field declaration or method definition.
pub(super) fn append_member_resolution_spans(
    unit: &CompiledUnit,
    sf: &SourceFile,
    source: &str,
    user_byte_len: usize,
    entries: &mut Vec<SpanFactEntry>,
) {
    let ast = &unit.staged.parsed.arena;
    let typed = &unit.staged.typed;
    let resolved = &unit.staged.resolved;
    let interner = &unit.interner;

    for (eid, mres) in typed.member_resolutions.iter() {
        let Some(expr_span) = ast.expr_span(eid) else {
            continue;
        };
        if expr_span.is_synthetic() || expr_span.start.as_usize() >= user_byte_len {
            continue;
        }
        let Some((recv, member_sym)) = expr_member_receiver_sym(ast, eid) else {
            continue;
        };
        let (ms, me) = find_member_ident_span(
            source,
            ast,
            recv,
            expr_span.end.as_usize(),
            member_sym,
            interner,
        )
        .unwrap_or((expr_span.start.as_usize(), expr_span.end.as_usize()));
        entries.push(build_member_span_entry(
            resolved, typed, interner, sf, ms as u32, me as u32, *mres,
        ));
    }
}

fn build_member_span_entry(
    resolved: &zed_resolve::ResolvedUnit,
    typed: &zed_check::TypedUnit,
    interner: &zed_intern::Interner,
    sf: &SourceFile,
    start_byte: u32,
    end_byte: u32,
    mres: MemberResolution,
) -> SpanFactEntry {
    let lc = sf.line_col(BytePos(start_byte));
    let line = (lc.line as usize).saturating_sub(1);
    let col = (lc.col as usize).saturating_sub(1);
    let (name, kind, ty_id, def_span) = match mres {
        MemberResolution::StructField {
            struct_def,
            field_name,
            field_span,
            field_ty,
            ..
        } => {
            let sname = resolved
                .def(struct_def)
                .map_or("", |d| interner.resolve_or_empty(d.name));
            let fname = interner.resolve_or_empty(field_name);
            (format!("{sname}.{fname}"), "field", field_ty, field_span)
        }
        MemberResolution::RecordField {
            field_name,
            field_ty,
        } => (
            interner.resolve_or_empty(field_name).to_owned(),
            "field",
            field_ty,
            zed_span::Span::new(zed_span::FileId(0), BytePos(start_byte), BytePos(end_byte)),
        ),
        MemberResolution::Method {
            method_def,
            method_name,
            method_span,
            ret_ty,
        } => {
            let kind = resolved.def(method_def).map_or("method", |d| match d.kind {
                DefKind::Method { .. } => "method",
                _ => "function",
            });
            (
                interner.resolve_or_empty(method_name).to_owned(),
                kind,
                typed.def_type(method_def).unwrap_or(ret_ty),
                method_span,
            )
        }
    };
    let dlc = if def_span.is_synthetic() {
        lc
    } else {
        sf.line_col(def_span.start)
    };
    SpanFactEntry {
        start_byte,
        end_byte,
        line,
        col,
        name,
        kind,
        inferred_type: Some(typed.arena.format_type(ty_id, interner)),
        failure_atoms: Vec::new(),
        def_line: (dlc.line as usize).saturating_sub(1),
        def_col: (dlc.col as usize).saturating_sub(1),
        def_start_byte: def_span.start.0,
        def_end_byte: def_span.end.0,
        is_def: false,
        foreign_abi: None,
    }
}

/// Extracts `(receiver_expr, member_sym)` from field or method-call AST nodes.
pub(super) fn expr_member_receiver_sym(ast: &AstArena, eid: ExprId) -> Option<(ExprId, SymId)> {
    match ast.expr(eid)? {
        Expr::Field { receiver, field }
        | Expr::SafeField { receiver, field }
        | Expr::MethodCall {
            receiver,
            method: field,
            ..
        }
        | Expr::MutMethodCall {
            receiver,
            method: field,
            ..
        } => Some((*receiver, *field)),
        _ => None,
    }
}
