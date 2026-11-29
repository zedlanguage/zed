//! Verified closed repair menu synthesis (`RepairOption` / `TextEdit`).
//!
//! Every candidate surface edit is validated against the input source text (when
//! available) via [`RepairOption::apply`] before attachment to a diagnostic,
//! guaranteeing valid UTF-8 boundaries, non-overlapping spans, and sound text
//! patching.

use zed_diag::{RepairOption, TextEdit};
use zed_intern::{Interner, SymId};
use zed_span::{BytePos, Span};
use zed_types::{TypeArena, TypeId, format_type};

/// Context describing where a fallible expression originated so repairs can
/// offer targeted guards (`if y != 0 { ... }`) in addition to `else` handlers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DivZeroOrigin {
    /// Span of the division/modulo expression itself.
    pub expr_span: Span,
    /// Span of the divisor expression `y` in `x / y`.
    pub divisor_span: Span,
}

/// Input bundle for [`synthesize_failure_repairs`].
#[derive(Clone, Copy, Debug)]
pub struct FailureRepairRequest<'a> {
    /// Optional raw source text for verifying every edit via `RepairOption::apply`.
    pub source: Option<&'a str>,
    /// Span of the fallible expression.
    pub expr_span: Span,
    /// Enclosing expected type (used to pick a typed fallback literal).
    pub expected: TypeId,
    /// Unhandled failure atom tags.
    pub unhandled_tags: &'a [SymId],
    /// Optional span of the enclosing return/binding type annotation.
    pub ret_annot_span: Option<Span>,
    /// Optional division provenance for `if <divisor> != 0` guard repairs.
    pub div_origin: Option<DivZeroOrigin>,
}

/// Synthesizes verified surface repairs for an unhandled failure atom on `req.expr_span`:
/// 1. Append ` else #<tag> -> <default>` directly onto the fallible expression.
/// 2. Guard a `#divByZero` divisor with `if <divisor> != 0 { <expr> } else { 0 }`.
/// 3. Widen an enclosing return-type annotation `-> T` to `-> T | #<tag>`.
#[must_use]
pub fn synthesize_failure_repairs(
    arena: &TypeArena,
    interner: &Interner,
    req: FailureRepairRequest<'_>,
) -> Vec<RepairOption> {
    let mut out = Vec::new();
    let Some(&first_tag) = req.unhandled_tags.first() else {
        return out;
    };
    let tag_name = interner.resolve(first_tag).unwrap_or("error");
    let default_val = default_fallback_for_expected(arena, req.expected);

    // Option 1: handle with `else #<tag> -> <default>`.
    let insert_at_end = Span::new(req.expr_span.file, req.expr_span.end, req.expr_span.end);
    let else_text = format!(" else #{tag_name} -> {default_val}");
    let else_opt = RepairOption::single(
        insert_at_end,
        else_text,
        format!("handle `#{tag_name}` with `else #{tag_name} -> {default_val}`"),
    );
    push_verified(&mut out, else_opt, req.source, req.expr_span);

    // Option 2: guard divisor with `if <rhs> != 0 { <expr> } else { <default> }`.
    if tag_name == "divByZero"
        && let Some(origin) = req.div_origin
        && let Some(src) = req.source
        && let (Some(expr_txt), Some(div_txt)) = (
            slice_span(src, origin.expr_span),
            slice_span(src, origin.divisor_span),
        )
    {
        let guarded = format!("if {div_txt} != 0 {{ {expr_txt} }} else {{ {default_val} }}");
        let guard_opt = RepairOption::single(
            origin.expr_span,
            guarded,
            format!("guard divisor `{div_txt}` with `if {div_txt} != 0`"),
        );
        push_verified(&mut out, guard_opt, req.source, origin.expr_span);
    }

    // Option 3: widen enclosing return type annotation.
    if let Some(ret_sp) = req.ret_annot_span {
        let mut union_suffix = String::new();
        for &tag in req.unhandled_tags {
            let name = interner.resolve(tag).unwrap_or("error");
            union_suffix.push_str(" | #");
            union_suffix.push_str(name);
        }
        let end_sp = Span::new(ret_sp.file, ret_sp.end, ret_sp.end);
        let widen_opt = RepairOption::single(
            end_sp,
            union_suffix.clone(),
            format!("widen return type annotation with `{union_suffix}`"),
        );
        push_verified(&mut out, widen_opt, req.source, ret_sp);
    }

    out
}

/// Synthesizes verified surface repairs for a return or binding type mismatch
/// (`found` does not satisfy `expected`), offering to widen the explicit type
/// annotation at `annot_span`.
#[must_use]
pub fn synthesize_mismatch_repairs(
    arena: &mut TypeArena,
    interner: &Interner,
    source: Option<&str>,
    annot_span: Option<Span>,
    expected: TypeId,
    found: TypeId,
) -> Vec<RepairOption> {
    let mut out = Vec::new();
    let Some(sp) = annot_span else {
        return out;
    };
    let widened = arena.union([expected, found]);
    let widened_str = format_type(arena, interner, widened);
    let found_str = format_type(arena, interner, found);

    let replace_found = RepairOption::single(
        sp,
        found_str.clone(),
        format!("change type annotation to `{found_str}`"),
    );
    push_verified(&mut out, replace_found, source, sp);

    if widened_str != found_str {
        let replace_wide = RepairOption::single(
            sp,
            widened_str.clone(),
            format!("widen type annotation to `{widened_str}`"),
        );
        push_verified(&mut out, replace_wide, source, sp);
    }
    out
}

/// Synthesizes a single-edit repair wrapping `span` with a prefix and suffix.
#[must_use]
pub fn wrap_span_repair(
    span: Span,
    prefix: &str,
    suffix: &str,
    description: impl Into<String>,
    source: Option<&str>,
) -> Option<RepairOption> {
    let start_edit = TextEdit {
        span: Span::new(span.file, span.start, span.start),
        replacement: prefix.to_owned(),
    };
    let end_edit = TextEdit {
        span: Span::new(span.file, span.end, span.end),
        replacement: suffix.to_owned(),
    };
    let opt = RepairOption::multi(description, vec![start_edit, end_edit]);
    if verify_repair(&opt, source, span) {
        Some(opt)
    } else {
        None
    }
}

fn push_verified(out: &mut Vec<RepairOption>, opt: RepairOption, source: Option<&str>, sp: Span) {
    if verify_repair(&opt, source, sp) {
        out.push(opt);
    }
}

fn verify_repair(opt: &RepairOption, source: Option<&str>, sp: Span) -> bool {
    if sp.start == BytePos(0) && sp.end == BytePos(0) && source.is_some_and(str::is_empty) {
        return false;
    }
    match source {
        Some(src) => opt.apply(src, sp.file).is_ok(),
        None => opt.edits.iter().all(|e| e.span.start <= e.span.end),
    }
}

fn slice_span(source: &str, span: Span) -> Option<&str> {
    let start = span.start.as_usize();
    let end = span.end.as_usize();
    if start < end
        && end <= source.len()
        && source.is_char_boundary(start)
        && source.is_char_boundary(end)
    {
        source.get(start..end)
    } else {
        None
    }
}

fn default_fallback_for_expected(arena: &TypeArena, expected: TypeId) -> &'static str {
    let carriers = arena.carriers(expected);
    if carriers.contains(zed_types::Carrier::Int) {
        "0"
    } else if carriers.contains(zed_types::Carrier::F64)
        || carriers.contains(zed_types::Carrier::F32)
    {
        "0.0"
    } else if carriers.contains(zed_types::Carrier::Rat) {
        "0r"
    } else if carriers.contains(zed_types::Carrier::Bool) {
        "false"
    } else if carriers.contains(zed_types::Carrier::Utf8String) {
        "\"\""
    } else if carriers.contains(zed_types::Carrier::Unit) {
        "()"
    } else {
        "0"
    }
}
