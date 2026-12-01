//! Verified closed `RepairOption` synthesizers for `match` exhaustiveness,
//! unreachable arms, and overlapping guarded or-patterns (`R2-02` `exhaust`).

use zed_diag::{RepairOption, RepairSafety};
use zed_span::{BytePos, Span};
use zed_syntax::ast::{AstArena, MatchArm};
use zed_types::{TypeArena, TypeId};

use crate::repairs::{default_fallback_for_expected, push_verified, slice_span};

/// Synthesizes verified repair options for a non-exhaustive `match`:
/// 1. Insert concrete missing witness arm(s) before the closing `}`.
/// 2. Insert a catch-all `_ -> <default>` arm before the closing `}`.
#[must_use]
pub(crate) fn synthesize_non_exhaustive_repairs(
    arena: &TypeArena,
    source: Option<&str>,
    match_span: Span,
    arms: &[MatchArm],
    witnesses: &[String],
    expected_ty: TypeId,
) -> Vec<RepairOption> {
    let mut out = Vec::new();
    let Some(insert_span) = match_closing_insert_span(source, match_span) else {
        return out;
    };
    let default_val = default_fallback_for_expected(arena, expected_ty);
    let prefix = arm_insert_prefix(source, match_span, arms, insert_span);

    if !witnesses.is_empty() {
        let joined: Vec<String> = witnesses
            .iter()
            .map(|w| format!("{w} -> {default_val}"))
            .collect();
        let replacement = format!("{prefix}{}", joined.join(", "));
        let desc = if witnesses.len() == 1 {
            format!("add missing arm `{} -> {default_val}`", witnesses[0])
        } else {
            format!("add missing arms `{}`", joined.join(", "))
        };
        let opt = RepairOption::single(insert_span, replacement, desc)
            .with_safety(RepairSafety::LocalControlOrFallback);
        push_verified(&mut out, opt, source, match_span);
    }

    let wild_opt = RepairOption::single(
        insert_span,
        format!("{prefix}_ -> {default_val}"),
        format!("add catch-all arm `_ -> {default_val}`"),
    )
    .with_safety(RepairSafety::LocalControlOrFallback);
    push_verified(&mut out, wild_opt, source, match_span);
    out
}

/// Synthesizes a verified delete-arm repair for an unreachable `match` arm.
#[must_use]
pub(crate) fn synthesize_unreachable_arm_repairs(
    source: Option<&str>,
    arm_span: Span,
) -> Vec<RepairOption> {
    let mut out = Vec::new();
    let delete_span = expand_arm_delete_span(source, arm_span);
    let opt = RepairOption::single(delete_span, "", "remove unreachable match arm")
        .with_safety(RepairSafety::BehaviorPreserving);
    push_verified(&mut out, opt, source, arm_span);
    out
}

/// Synthesizes a verified split-arms repair for an arm whose top-level guarded
/// or-pattern has overlapping alternatives with binders (`L2.7b`).
#[must_use]
pub(crate) fn synthesize_guarded_or_split_repair(
    ast: &AstArena,
    source: Option<&str>,
    arm: MatchArm,
    alts: &[zed_syntax::ast::PatId],
) -> Vec<RepairOption> {
    let mut out = Vec::new();
    let Some(replacement) = build_guarded_or_split_text(ast, source, arm, alts) else {
        return out;
    };
    let opt = RepairOption::single(
        arm.span,
        replacement,
        "split guarded or-pattern into separate arms",
    )
    .with_safety(RepairSafety::BehaviorPreserving);
    push_verified(&mut out, opt, source, arm.span);
    out
}

fn build_guarded_or_split_text(
    ast: &AstArena,
    source: Option<&str>,
    arm: MatchArm,
    alts: &[zed_syntax::ast::PatId],
) -> Option<String> {
    let src = source?;
    let guard_txt = span_text(src, ast.expr_span(arm.guard?))?;
    let body_txt = span_text(src, ast.expr_span(arm.body))?;
    let mut pieces = Vec::with_capacity(alts.len());
    for &alt in alts {
        let alt_txt = span_text(src, ast.pat_span(alt))?;
        pieces.push(format!("{alt_txt} where {guard_txt} -> {body_txt}"));
    }
    Some(pieces.join(", "))
}

fn span_text(src: &str, span: Option<Span>) -> Option<&str> {
    slice_span(src, span?)
}

fn match_closing_insert_span(source: Option<&str>, match_span: Span) -> Option<Span> {
    if let Some(src) = source {
        let slice = slice_span(src, match_span)?;
        let close_rel = slice.rfind('}')?;
        let close_abs = match_span.start.as_usize().saturating_add(close_rel);
        let pos = BytePos(u32::try_from(close_abs).unwrap_or(match_span.end.0));
        return Some(Span::new(match_span.file, pos, pos));
    }
    let pos = BytePos(match_span.end.0.saturating_sub(1));
    Some(Span::new(match_span.file, pos, pos))
}

fn arm_insert_prefix(
    source: Option<&str>,
    match_span: Span,
    arms: &[MatchArm],
    insert_span: Span,
) -> &'static str {
    let Some(last) = arms.last() else {
        return " ";
    };
    let Some(src) = source else {
        return ", ";
    };
    let between = Span::new(match_span.file, last.span.end, insert_span.start);
    let tail = slice_span(src, between).unwrap_or("");
    if tail.trim_start().starts_with(',') {
        " "
    } else {
        ", "
    }
}

fn expand_arm_delete_span(source: Option<&str>, arm_span: Span) -> Span {
    let Some(src) = source else {
        return arm_span;
    };
    let bytes = src.as_bytes();
    let mut end = arm_span.end.as_usize();
    while end < bytes.len() && bytes[end].is_ascii_whitespace() {
        end += 1;
    }
    if end < bytes.len() && bytes[end] == b',' {
        end += 1;
    } else {
        end = arm_span.end.as_usize();
    }
    Span::new(
        arm_span.file,
        arm_span.start,
        BytePos(u32::try_from(end).unwrap_or(arm_span.end.0)),
    )
}
