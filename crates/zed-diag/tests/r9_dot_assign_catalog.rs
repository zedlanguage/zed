//! Catalog and verified repair-builder contract tests for default-local /
//! dot-exposed block syntax, brace-less `if..then..else`, loop single-mutation,
//! and unused computed-value diagnostics.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_diag::{
    E_BLOCK_BARE_WITH_EXPOSED, E_BRANCH_EXPOSED_MISMATCH, E_DOT_EXPOSED_UNBOUND_BLOCK,
    E_DOT_ON_STATE_UPDATE, E_DOT_WILDCARD, E_DUPLICATE_NEXT_STATE_ASSIGN, E_EMPTY_DOT_EXPOSURE,
    E_IF_THEN_MISSING_ELSE, E_LEADING_DOT_EXPR, E_MIXED_IF_BRANCH_FORM, E_REDUNDANT_DOT_EXPOSURE,
    E_RETIRED_LOCAL_BINDING, E_SYN_BARE_ELSE, E_TOP_LEVEL_DOT_BINDING, RepairSafety, Severity,
    W_REDUNDANT_SELF_NEXT_ASSIGN, W_UNUSED_VALUE, all_rules, lookup_rule,
    repair_delete_retired_local, repair_discard_unused_expr, repair_insert_leading_dot,
    repair_move_dot_to_initial, repair_remove_redundant_self_next_assign, repair_strip_leading_dot,
    repair_wrap_arm_in_braces, repairs_if_then_missing_else, repairs_missing_semi_before_dot_bind,
};
use zed_span::{BytePos, FileId, Span};

type TestRes = Result<(), Box<dyn Error>>;

const NEW_ERROR_CODES: [&str; 14] = [
    E_BLOCK_BARE_WITH_EXPOSED,
    E_BRANCH_EXPOSED_MISMATCH,
    E_DOT_EXPOSED_UNBOUND_BLOCK,
    E_DOT_ON_STATE_UPDATE,
    E_DOT_WILDCARD,
    E_DUPLICATE_NEXT_STATE_ASSIGN,
    E_EMPTY_DOT_EXPOSURE,
    E_IF_THEN_MISSING_ELSE,
    E_LEADING_DOT_EXPR,
    E_MIXED_IF_BRANCH_FORM,
    E_REDUNDANT_DOT_EXPOSURE,
    E_RETIRED_LOCAL_BINDING,
    E_SYN_BARE_ELSE,
    E_TOP_LEVEL_DOT_BINDING,
];

const NEW_WARNING_CODES: [&str; 2] = [W_REDUNDANT_SELF_NEXT_ASSIGN, W_UNUSED_VALUE];

#[test]
fn all_fifteen_dot_assign_codes_are_registered_sorted_and_renderable() -> TestRes {
    let rules = all_rules();
    for pair in rules.windows(2) {
        assert!(
            pair[0].code < pair[1].code,
            "catalog not strictly sorted: {} >= {}",
            pair[0].code,
            pair[1].code
        );
    }
    for code in NEW_ERROR_CODES {
        let entry = lookup_rule(code).ok_or_else(|| format!("missing error rule {code}"))?;
        assert_eq!(entry.severity, Severity::Error);
        assert_eq!(lookup_rule(&code.to_ascii_lowercase()), Some(entry));
        assert!(entry.render_plain().contains(code));
        assert!(entry.render_json().contains(code));
    }
    for code in NEW_WARNING_CODES {
        let entry = lookup_rule(code).ok_or_else(|| format!("missing warning rule {code}"))?;
        assert_eq!(entry.severity, Severity::Warning);
        assert_eq!(lookup_rule(&code.to_ascii_lowercase()), Some(entry));
        assert!(entry.render_plain().contains(code));
        assert!(entry.render_json().contains(code));
    }
    Ok(())
}

fn span_of(file: FileId, src: &str, needle: &str) -> Result<Span, Box<dyn Error>> {
    let start = src
        .find(needle)
        .ok_or_else(|| format!("needle `{needle}` not found in `{src}`"))?;
    let end = start + needle.len();
    Ok(Span::new(
        file,
        BytePos(u32::try_from(start)?),
        BytePos(u32::try_from(end)?),
    ))
}

#[test]
fn dot_assign_repair_builders_apply_cleanly_with_exact_safety_tiers() -> TestRes {
    let f = FileId(0);

    let s1 = "f() { local x = 1; x }";
    let r1 = repair_delete_retired_local(span_of(f, s1, "local ")?);
    assert_eq!(r1.safety, RepairSafety::BehaviorPreserving);
    assert_eq!(r1.apply(s1, f)?, "f() { x = 1; x }");

    let s2 = ".CONST = 1;";
    let r2 = repair_strip_leading_dot(
        span_of(f, s2, ".")?,
        "remove leading `.`",
        RepairSafety::BehaviorPreserving,
    );
    assert_eq!(r2.apply(s2, f)?, "CONST = 1;");

    let s3 = "f() { x = 1; }";
    let x_pos = span_of(f, s3, "x")?;
    let r3 = repair_insert_leading_dot(
        Span::new(f, x_pos.start, x_pos.start),
        "expose `x` with leading `.`",
        RepairSafety::BehaviorPreserving,
    );
    assert_eq!(r3.apply(s3, f)?, "f() { .x = 1; }");

    let s4 = "loop i { initial x = 0; while i < 4; .x' = x + 1; }";
    let init_x = span_of(f, s4, "x = 0")?;
    let dot_sp = span_of(f, s4, ".x'")?;
    let r4 = repair_move_dot_to_initial(
        Span::new(f, dot_sp.start, BytePos(dot_sp.start.0 + 1)),
        Span::new(f, init_x.start, init_x.start),
        "x",
    );
    assert_eq!(
        r4.apply(s4, f)?,
        "loop i { initial .x = 0; while i < 4; x' = x + 1; }"
    );

    let s5 = "f() { g().x = 1; }";
    let dot5 = span_of(f, s5, ".x")?;
    let eq5 = span_of(f, s5, "=")?;
    let [r5a, r5b] =
        repairs_missing_semi_before_dot_bind(Span::new(f, dot5.start, dot5.start), eq5);
    assert_eq!(r5a.apply(s5, f)?, "f() { g(); .x = 1; }");
    assert_eq!(r5b.apply(s5, f)?, "f() { g().x == 1; }");
    Ok(())
}

#[test]
fn if_loop_and_unused_repair_builders_apply_cleanly() -> TestRes {
    let f = FileId(0);
    let s6 = "f(c: bool) { if c then log(); }";
    let then_sp = span_of(f, s6, "then ")?;
    let body_sp = span_of(f, s6, "log()")?;
    let [r6a, r6b] = repairs_if_then_missing_else(
        Span::new(f, body_sp.end, body_sp.end),
        Span::new(f, then_sp.start, body_sp.start),
        Span::new(f, body_sp.end, body_sp.end),
    );
    assert_eq!(r6a.apply(s6, f)?, "f(c: bool) { if c then log() else {}; }");
    assert_eq!(r6b.apply(s6, f)?, "f(c: bool) { if c { log(); }; }");

    let s7 = "f(c: bool) -> int = if c { 1 } else 2;";
    let arm7 = span_of(f, s7, "2")?;
    let r7 = repair_wrap_arm_in_braces(
        Span::new(f, arm7.start, arm7.start),
        Span::new(f, arm7.end, arm7.end),
    );
    assert_eq!(r7.safety, RepairSafety::FormatOnly);
    assert_eq!(
        r7.apply(s7, f)?,
        "f(c: bool) -> int = if c { 1 } else { 2 };"
    );

    let s8 = "loop i { initial .x = 0; x' = x; }";
    let r8 = repair_remove_redundant_self_next_assign(span_of(f, s8, "x' = x; ")?, "x");
    assert_eq!(r8.apply(s8, f)?, "loop i { initial .x = 0; }");

    let s9 = "f() { compute(); 0 }";
    let c9 = span_of(f, s9, "compute()")?;
    let r9 = repair_discard_unused_expr(Span::new(f, c9.start, c9.start));
    assert_eq!(r9.apply(s9, f)?, "f() { _ = compute(); 0 }");
    Ok(())
}
