//! Full static checker + runtime value/loop-stage inspector report builder and JSON encoder.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt::Write as _;

use zed_intern::Interner;
use zed_kernel::{EvalValueTrace, Value};
use zed_resolve::{DefId, DefInfo, DefKind};
use zed_span::{BytePos, FileId, SourceMap, Span};
use zed_stage::StagedUnit;
use zed_syntax::{Token, TokenKind, lex_recovering};

use crate::inspect_meta::{InspectorMeta, StageRow};
use crate::inspect_walk::{
    append_script_stmt_and_tail_lines, collect_expr_symbols, find_ident_token,
};
use crate::json::{format_surface, push_json_str};
use crate::span_map::{SpanMapper, Utf16Index};

/// One inspectable symbol occurrence or computed line expression in visible user source.
#[derive(Clone, Debug)]
pub struct InspectSymbol {
    pub start: u32,
    pub end: u32,
    pub line: u32,
    pub col: u32,
    pub name: String,
    pub kind: &'static str,
    pub ty: String,
    pub units: Option<String>,
    pub taints: Vec<String>,
    pub traits: Vec<String>,
    pub effects: Vec<String>,
    pub annotations: Vec<String>,
    pub value: Option<String>,
    pub stages: Option<Vec<StageRow>>,
    pub total_stages: Option<usize>,
}

/// Ordered computed entries unfolded beneath a 1-based line in `"Show values"` mode.
#[derive(Clone, Debug)]
pub struct InspectLine {
    pub line: u32,
    pub entries: Vec<InspectSymbol>,
}

/// Complete static + runtime symbol and per-line inspection payload.
#[derive(Clone, Debug, Default)]
pub struct InspectionReport {
    pub symbols: Vec<InspectSymbol>,
    pub lines: Vec<InspectLine>,
}

pub(crate) struct BuildCtx<'a> {
    pub(crate) user_source: &'a str,
    pub(crate) user_sources: &'a SourceMap,
    pub(crate) user_file: FileId,
    pub(crate) mapper: &'a SpanMapper,
    pub(crate) utf16: Utf16Index,
    pub(crate) tokens: Vec<Token>,
    pub(crate) meta: InspectorMeta<'a>,
    pub(crate) main_result: Option<&'a Value>,
}

/// Walks every user-visible definition, reference, call, member access, and return expression
/// to assemble exact visible UTF-16 token spans, checker metadata, and runtime value/stage tables.
#[must_use]
#[expect(
    clippy::too_many_arguments,
    reason = "joins raw user source/map, effective mapper, staged checker, and runtime trace"
)]
pub fn build_inspection_report(
    user_source: &str,
    user_sources: &SourceMap,
    user_file: FileId,
    effective_src: &str,
    mapper: &SpanMapper,
    staged: &StagedUnit,
    interner: &Interner,
    trace: Option<&EvalValueTrace>,
    main_result: Option<&Value>,
) -> InspectionReport {
    let mut lex_int = Interner::new();
    let lexed = lex_recovering(user_file, user_source, &mut lex_int);
    let ctx = BuildCtx {
        user_source,
        user_sources,
        user_file,
        mapper,
        utf16: Utf16Index::new(user_source),
        tokens: lexed.tokens,
        meta: InspectorMeta::build(staged, interner, effective_src, trace),
        main_result,
    };

    let mut def_syms: Vec<(u32, u32, InspectSymbol)> = Vec::new();
    let mut line_buckets: BTreeMap<u32, Vec<InspectSymbol>> = BTreeMap::new();
    collect_def_symbols(&ctx, &mut def_syms, &mut line_buckets);

    let mut ref_syms: Vec<(u32, u32, InspectSymbol)> = Vec::new();
    collect_expr_symbols(&ctx, &mut ref_syms);

    append_script_stmt_and_tail_lines(&ctx, &mut line_buckets);

    let symbols = merge_non_overlapping(def_syms, ref_syms);
    let lines = line_buckets
        .into_iter()
        .filter(|(_, entries)| !entries.is_empty())
        .map(|(line, entries)| InspectLine { line, entries })
        .collect();
    InspectionReport { symbols, lines }
}

fn collect_def_symbols(
    ctx: &BuildCtx<'_>,
    out: &mut Vec<(u32, u32, InspectSymbol)>,
    line_buckets: &mut BTreeMap<u32, Vec<InspectSymbol>>,
) {
    for (def_id, info) in ctx.meta.staged.resolved.defs.iter_enumerated() {
        if matches!(
            info.kind,
            DefKind::Prelude { .. }
                | DefKind::Import { .. }
                | DefKind::Type
                | DefKind::TypeParam
                | DefKind::Struct
        ) {
            continue;
        }
        let name = ctx.meta.interner.resolve_or_empty(info.name);
        if name.is_empty() || name == "main" || name.starts_with("__zed_") {
            continue;
        }
        let Some(decl_sp) = ctx.mapper.map_symbol_span(info.span, ctx.user_file) else {
            continue;
        };
        let Some(tok_sp) = pinpoint_def_token(ctx, info, name, decl_sp) else {
            continue;
        };
        let Some(sym) = build_def_symbol(ctx, def_id, name, tok_sp) else {
            continue;
        };
        if should_show_def_on_line(&sym) {
            line_buckets.entry(sym.line).or_default().push(sym.clone());
        }
        out.push((tok_sp.start.0, tok_sp.end.0, sym));
    }
}

fn pinpoint_def_token(
    ctx: &BuildCtx<'_>,
    info: &DefInfo,
    name: &str,
    decl_sp: Span,
) -> Option<Span> {
    let start_idx = skip_leading_annots(&ctx.tokens, decl_sp.start.0, decl_sp.end.0);
    let scan_from = ctx
        .tokens
        .get(start_idx)
        .map_or(decl_sp.start.0, |t| t.span.start.0.max(decl_sp.start.0));
    let after_dot = matches!(info.kind, DefKind::Method { .. });
    find_ident_token(ctx, scan_from, decl_sp.end.0, name, after_dot)
        .or_else(|| find_ident_token(ctx, scan_from, decl_sp.end.0, name, false))
}

fn skip_leading_annots(tokens: &[Token], start_byte: u32, end_byte: u32) -> usize {
    let mut i = tokens.partition_point(|t| t.span.end.0 <= start_byte);
    while let Some(tok) = tokens.get(i) {
        if tok.span.start.0 >= end_byte || tok.kind != TokenKind::At {
            break;
        }
        i += 1;
        if tokens
            .get(i)
            .is_some_and(|t| matches!(t.kind, TokenKind::Ident(_)))
        {
            i += 1;
        }
        if tokens.get(i).is_some_and(|t| t.kind == TokenKind::LParen) {
            let mut depth = 1i32;
            i += 1;
            while let Some(inner) = tokens.get(i) {
                if inner.kind == TokenKind::LParen {
                    depth += 1;
                } else if inner.kind == TokenKind::RParen {
                    depth -= 1;
                    if depth == 0 {
                        i += 1;
                        break;
                    }
                }
                i += 1;
            }
        }
    }
    i
}

fn should_show_def_on_line(sym: &InspectSymbol) -> bool {
    match sym.kind {
        "binding" | "loopVar" | "fn" => true,
        "param" => {
            sym.value.is_some()
                || sym.units.is_some()
                || !sym.taints.is_empty()
                || !sym.annotations.is_empty()
        }
        _ => false,
    }
}

pub(crate) fn build_def_symbol(
    ctx: &BuildCtx<'_>,
    def_id: DefId,
    name: &str,
    tok_sp: Span,
) -> Option<InspectSymbol> {
    let kind = ctx.meta.def_kind_str(def_id);
    let ty = ctx.meta.format_def_type(def_id);
    let units = ctx.meta.def_units(def_id);
    let taints = ctx.meta.def_taints(def_id);
    let traits = ctx.meta.def_traits(def_id);
    let effects = ctx.meta.def_effects(def_id);
    let annotations = ctx.meta.def_annotations(def_id);
    let (mut value, stage_pair) = ctx.meta.runtime_value_and_stages(def_id, kind);
    if value.is_none()
        && kind == "binding"
        && let Some(Value::Record(rec)) = ctx.main_result
        && let Some(info) = ctx.meta.staged.resolved.def(def_id)
        && let Some(fv) = rec.get(&info.name)
    {
        value = Some(format_surface(fv, ctx.meta.interner));
    }
    if ty == "_"
        && units.is_none()
        && taints.is_empty()
        && annotations.is_empty()
        && value.is_none()
    {
        return None;
    }
    let (stages, total_stages) = match stage_pair {
        Some((rows, total)) => (Some(rows), Some(total)),
        None => (None, None),
    };
    Some(finish_symbol(
        ctx,
        tok_sp,
        name.to_owned(),
        kind,
        ty,
        units,
        taints,
        traits,
        effects,
        annotations,
        value,
        stages,
        total_stages,
    ))
}

#[expect(
    clippy::too_many_arguments,
    reason = "flat symbol constructor converting byte spans to UTF-16 + 1-based line/col"
)]
pub(crate) fn finish_symbol(
    ctx: &BuildCtx<'_>,
    sp: Span,
    name: String,
    kind: &'static str,
    ty: String,
    units: Option<String>,
    taints: Vec<String>,
    traits: Vec<String>,
    effects: Vec<String>,
    annotations: Vec<String>,
    value: Option<String>,
    stages: Option<Vec<StageRow>>,
    total_stages: Option<usize>,
) -> InspectSymbol {
    let lc = ctx
        .user_sources
        .line_col(ctx.user_file, BytePos(sp.start.0))
        .unwrap_or(zed_span::LineCol { line: 1, col: 1 });
    InspectSymbol {
        start: ctx.utf16.byte_to_utf16(sp.start.0),
        end: ctx.utf16.byte_to_utf16(sp.end.0),
        line: lc.line,
        col: lc.col,
        name,
        kind,
        ty,
        units,
        taints,
        traits,
        effects,
        annotations,
        value,
        stages,
        total_stages,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "line-level synthetic expression entry constructor"
)]
pub(crate) fn finish_symbol_at_line(
    ctx: &BuildCtx<'_>,
    sp: Span,
    line: u32,
    name: String,
    kind: &'static str,
    ty: String,
    units: Option<String>,
    taints: Vec<String>,
    traits: Vec<String>,
    effects: Vec<String>,
    value: Option<String>,
) -> InspectSymbol {
    let mut s = finish_symbol(
        ctx,
        sp,
        name,
        kind,
        ty,
        units,
        taints,
        traits,
        effects,
        Vec::new(),
        value,
        None,
        None,
    );
    s.line = line;
    s
}

fn merge_non_overlapping(
    defs: Vec<(u32, u32, InspectSymbol)>,
    refs: Vec<(u32, u32, InspectSymbol)>,
) -> Vec<InspectSymbol> {
    let mut tagged: Vec<(u32, u32, u8, InspectSymbol)> =
        Vec::with_capacity(defs.len() + refs.len());
    for (s, e, sym) in defs {
        if s < e {
            tagged.push((s, e, 0, sym));
        }
    }
    for (s, e, sym) in refs {
        if s < e {
            tagged.push((s, e, 1, sym));
        }
    }
    tagged.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
    let mut out: Vec<InspectSymbol> = Vec::with_capacity(tagged.len());
    let mut last_end = 0u32;
    for (s, e, _, sym) in tagged {
        if s >= last_end {
            last_end = e;
            out.push(sym);
        }
    }
    out
}

/// Appends `,"symbols":[...],"lines":[...]` onto a JSON object buffer.
pub fn push_inspection_fields(out: &mut String, report: &InspectionReport) {
    out.push_str(",\"symbols\":[");
    for (i, sym) in report.symbols.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_symbol_json(out, sym);
    }
    out.push_str("],\"lines\":[");
    for (i, ln) in report.lines.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{{\"line\":{},\"entries\":[", ln.line);
        for (j, entry) in ln.entries.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            push_symbol_json(out, entry);
        }
        out.push_str("]}");
    }
    out.push(']');
}

fn push_symbol_json(out: &mut String, sym: &InspectSymbol) {
    let _ = write!(
        out,
        "{{\"start\":{},\"end\":{},\"line\":{},\"col\":{},\"name\":",
        sym.start, sym.end, sym.line, sym.col
    );
    push_json_str(out, &sym.name);
    out.push_str(",\"kind\":");
    push_json_str(out, sym.kind);
    out.push_str(",\"type\":");
    push_json_str(out, &sym.ty);
    out.push_str(",\"units\":");
    push_opt_str(out, sym.units.as_deref());
    out.push_str(",\"taints\":");
    push_str_slice(out, &sym.taints);
    out.push_str(",\"traits\":");
    push_str_slice(out, &sym.traits);
    out.push_str(",\"effects\":");
    push_str_slice(out, &sym.effects);
    out.push_str(",\"annotations\":");
    push_str_slice(out, &sym.annotations);
    out.push_str(",\"value\":");
    push_opt_str(out, sym.value.as_deref());
    if let Some(rows) = &sym.stages {
        out.push_str(",\"stages\":[");
        for (i, r) in rows.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "{{\"step\":{},\"value\":", r.step);
            push_json_str(out, &r.value);
            out.push('}');
        }
        let total = sym.total_stages.unwrap_or(rows.len());
        let _ = write!(out, "],\"totalStages\":{total}");
    }
    out.push('}');
}

fn push_opt_str(out: &mut String, val: Option<&str>) {
    match val {
        Some(s) => push_json_str(out, s),
        None => out.push_str("null"),
    }
}

fn push_str_slice(out: &mut String, items: &[String]) {
    out.push('[');
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(out, item);
    }
    out.push(']');
}
