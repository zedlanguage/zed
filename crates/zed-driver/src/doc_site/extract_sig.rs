//! Canonical signature formatting, field/law extraction, and `///`/`//!`
//! comment-line helpers for [`super::extract`] (`R9-04c` `ZedDoc`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_intern::Interner;
use zed_syntax::ast::{AstArena, InterfaceMember, Param, StructField, Type, TypeId, TypeParamDecl};
use zed_syntax::{SyntaxMode, format_expr_with_mode, format_type};

use super::extract::{DocField, DocLaw};
use super::parse_doc::parse_zed_doc;

#[derive(Clone, Copy)]
pub(super) struct SigFmtCtx<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) mode: SyntaxMode,
    pub(super) document_private: bool,
}

pub(super) fn format_fn_sig(
    local: bool,
    receiver: Option<&str>,
    name: &str,
    params: &[Param],
    ret_ty: Option<TypeId>,
    ctx: SigFmtCtx<'_>,
) -> String {
    let mut out = String::new();
    if local {
        out.push_str("local ");
    }
    if let Some(r) = receiver {
        out.push_str(r);
        out.push('.');
    }
    out.push_str(name);
    out.push('(');
    for (idx, p) in params.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        if p.positional {
            out.push_str("positional ");
        }
        out.push_str(ctx.interner.resolve_or_empty(p.name));
        if let Some(tid) = p.ty {
            out.push_str(": ");
            out.push_str(&format_type(ctx.ast, ctx.interner, tid));
        }
        if let Some(def) = p.default {
            out.push_str(" = ");
            out.push_str(&format_expr_with_mode(ctx.ast, ctx.interner, def, ctx.mode));
        }
    }
    out.push(')');
    if let Some(rt) = ret_ty {
        out.push_str(" -> ");
        out.push_str(&format_type(ctx.ast, ctx.interner, rt));
    }
    out
}

pub(super) fn format_nominal_sig(
    local: bool,
    kw: &str,
    name: &str,
    type_params: &[TypeParamDecl],
    interner: &Interner,
) -> String {
    let mut out = String::new();
    if local {
        out.push_str("local ");
    }
    let _ = write!(out, "{kw} {name}");
    if !type_params.is_empty() {
        out.push('(');
        for (i, tp) in type_params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            if tp.positional {
                out.push_str("positional ");
            }
            out.push_str(interner.resolve_or_empty(tp.name));
        }
        out.push(')');
    }
    out
}

pub(super) fn extract_type_param_names(tps: &[TypeParamDecl], interner: &Interner) -> Vec<String> {
    tps.iter()
        .map(|tp| interner.resolve_or_empty(tp.name).to_owned())
        .collect()
}

pub(super) fn extract_struct_fields(
    lines: &[&str],
    line_starts: &[usize],
    fields: &[StructField],
    ctx: SigFmtCtx<'_>,
) -> Vec<DocField> {
    let mut out = Vec::new();
    for f in fields {
        if let StructField::Typed {
            local,
            name,
            ty,
            default,
            span,
        } = f
        {
            if *local && !ctx.document_private {
                continue;
            }
            out.push(DocField {
                name: ctx.interner.resolve_or_empty(*name).to_owned(),
                ty: format_type(ctx.ast, ctx.interner, *ty),
                default: default.map(|e| format_expr_with_mode(ctx.ast, ctx.interner, e, ctx.mode)),
                is_local: *local,
                doc_lines: extract_preceding_doc_lines(line_starts, lines, span.start.as_usize()),
            });
        }
    }
    out
}

pub(super) fn extract_interface_members(
    lines: &[&str],
    line_starts: &[usize],
    members: &[InterfaceMember],
    ctx: SigFmtCtx<'_>,
) -> (Vec<DocField>, Vec<DocLaw>) {
    let mut flds = Vec::new();
    let mut laws = Vec::new();
    for m in members {
        match m {
            InterfaceMember::Field { name, ty, span } => {
                flds.push(DocField {
                    name: ctx.interner.resolve_or_empty(*name).to_owned(),
                    ty: format_type(ctx.ast, ctx.interner, *ty),
                    default: None,
                    is_local: false,
                    doc_lines: extract_preceding_doc_lines(
                        line_starts,
                        lines,
                        span.start.as_usize(),
                    ),
                });
            }
            InterfaceMember::Law {
                name,
                params,
                body,
                span,
            } => {
                let lname = ctx.interner.resolve_or_empty(*name).to_owned();
                let header = format_fn_sig(false, None, &lname, params, None, ctx);
                let body_s = format_expr_with_mode(ctx.ast, ctx.interner, *body, ctx.mode);
                let doc_lines =
                    extract_preceding_doc_lines(line_starts, lines, span.start.as_usize());
                let doc = parse_zed_doc(&doc_lines);
                laws.push(DocLaw {
                    name: lname,
                    signature: format!("law {header} = {body_s}"),
                    doc_lines,
                    doc,
                });
            }
            InterfaceMember::Import { .. } => {}
        }
    }
    (flds, laws)
}

pub(super) fn collect_failure_atoms(
    ret_ty: Option<TypeId>,
    ast: &AstArena,
    interner: &Interner,
) -> Vec<String> {
    let Some(root) = ret_ty else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        match ast.ty(tid) {
            Some(Type::Atom(s)) | Some(Type::AtomApply { name: s, .. }) => {
                let atom = format!("#{}", interner.resolve_or_empty(*s));
                if !out.contains(&atom) {
                    out.push(atom);
                }
            }
            Some(Type::Or(items)) | Some(Type::And(items)) => {
                for &it in items.iter().rev() {
                    stack.push(it);
                }
            }
            _ => {}
        }
    }
    out
}

pub(super) fn compute_line_starts(source: &str) -> Vec<usize> {
    let mut starts = vec![0usize];
    for (idx, &b) in source.as_bytes().iter().enumerate() {
        if b == b'\n' {
            starts.push(idx + 1);
        }
    }
    starts
}

pub(super) fn line_index_for_byte(line_starts: &[usize], byte_start: usize) -> usize {
    line_starts
        .partition_point(|&pos| pos <= byte_start)
        .saturating_sub(1)
}

fn strip_doc_prefix(line: &str, prefix: &str) -> Option<String> {
    let trimmed = line.trim_start();
    let rest = trimmed.strip_prefix(prefix)?;
    Some(rest.strip_prefix(' ').unwrap_or(rest).to_owned())
}

pub(super) fn extract_module_doc_lines(lines: &[&str]) -> Vec<String> {
    let mut i = 0usize;
    while i < lines.len() && lines[i].trim().is_empty() {
        i += 1;
    }
    let Some(first) = lines.get(i).copied() else {
        return Vec::new();
    };
    if first.trim_start().starts_with("//!") {
        let mut out = Vec::new();
        while let Some(l) = lines.get(i).copied() {
            if let Some(rest) = strip_doc_prefix(l, "//!") {
                out.push(rest);
                i += 1;
            } else {
                break;
            }
        }
        return out;
    }
    if first.trim_start().starts_with("///") {
        let mut out = Vec::new();
        while let Some(l) = lines.get(i).copied() {
            if let Some(rest) = strip_doc_prefix(l, "///") {
                out.push(rest);
                i += 1;
            } else {
                break;
            }
        }
        if lines.get(i).is_none_or(|l| l.trim().is_empty()) {
            return out;
        }
    }
    Vec::new()
}

pub(super) fn extract_preceding_doc_lines(
    line_starts: &[usize],
    lines: &[&str],
    byte_start: usize,
) -> Vec<String> {
    let line_idx = line_index_for_byte(line_starts, byte_start);
    let mut rev = Vec::new();
    let mut cur = line_idx;
    while cur > 0 {
        cur -= 1;
        let line = lines.get(cur).copied().unwrap_or("");
        let trimmed = line.trim_start();
        if let Some(rest) = strip_doc_prefix(line, "///") {
            rev.push(rest);
        } else if trimmed.starts_with('@') {
            continue;
        } else {
            break;
        }
    }
    rev.reverse();
    rev
}
