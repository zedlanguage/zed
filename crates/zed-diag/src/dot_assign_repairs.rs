//! Permanent diagnostic codes and closed verified repair-option builders for
//! default-local/dot-exposed block syntax, brace-less `if..then..else`, loop
//! single-mutation checks, and unused computed-value warnings.

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::repair::{RepairOption, RepairSafety, TextEdit};

/// Retired `local` keyword inside a block body.
pub const E_RETIRED_LOCAL_BINDING: &str = "E_RETIRED_LOCAL_BINDING";
/// Leading `.` exposure on a unit top-level declaration.
pub const E_TOP_LEVEL_DOT_BINDING: &str = "E_TOP_LEVEL_DOT_BINDING";
/// Leading `.` exposure inside a non-bindable or discarded block context.
pub const E_DOT_EXPOSED_UNBOUND_BLOCK: &str = "E_DOT_EXPOSED_UNBOUND_BLOCK";
/// Leading `.` applied to wildcard `_`.
pub const E_DOT_WILDCARD: &str = "E_DOT_WILDCARD";
/// Redundant inner `.` inside whole-group dot-exposed destructuring.
pub const E_REDUNDANT_DOT_EXPOSURE: &str = "E_REDUNDANT_DOT_EXPOSURE";
/// Whole-group dot shorthand containing only wildcards.
pub const E_EMPTY_DOT_EXPOSURE: &str = "E_EMPTY_DOT_EXPOSURE";
/// Leading `.` used in expression position instead of block-binding LHS.
pub const E_LEADING_DOT_EXPR: &str = "E_LEADING_DOT_EXPR";
/// Leading `.` applied to a next-state update (`x'`) or frame boundary.
pub const E_DOT_ON_STATE_UPDATE: &str = "E_DOT_ON_STATE_UPDATE";
/// Block mixes dot-exposed field bindings with a bare return expression.
pub const E_BLOCK_BARE_WITH_EXPOSED: &str = "E_BLOCK_BARE_WITH_EXPOSED";
/// Conditional or `match` branches expose mismatched dot-exposed field sets.
pub const E_BRANCH_EXPOSED_MISMATCH: &str = "E_BRANCH_EXPOSED_MISMATCH";
/// Loop-carried variable assigned more than once on a reachable iteration path.
pub const E_DUPLICATE_NEXT_STATE_ASSIGN: &str = "E_DUPLICATE_NEXT_STATE_ASSIGN";
/// Conditional mixes brace-less `then <expr>` and braced `{ ... }` branches.
pub const E_MIXED_IF_BRANCH_FORM: &str = "E_MIXED_IF_BRANCH_FORM";
/// Brace-less `if cond then expr` omits its required `else` branch.
pub const E_IF_THEN_MISSING_ELSE: &str = "E_IF_THEN_MISSING_ELSE";
/// Bare `e else d` without an explicit failure-atom pattern (`#atom ->` or `_ ->`).
pub const E_SYN_BARE_ELSE: &str = "E_SYN_BARE_ELSE";
/// Computed local binding or non-`Empty` expression statement has no consumer.
pub const W_UNUSED_VALUE: &str = "W_UNUSED_VALUE";
/// Redundant no-op loop self-assignment `x' = x;` on an unshadowed loop variable.
pub const W_REDUNDANT_SELF_NEXT_ASSIGN: &str = "W_REDUNDANT_SELF_NEXT_ASSIGN";

/// Builds a behavior-preserving repair deleting retired block-level `local `.
#[must_use]
pub fn repair_delete_retired_local(delete_span: Span) -> RepairOption {
    RepairOption::single(
        delete_span,
        "",
        "remove retired `local` keyword (block bindings are local by default)",
    )
    .with_safety(RepairSafety::BehaviorPreserving)
}

/// Builds a repair removing an invalid or redundant leading `.`.
#[must_use]
pub fn repair_strip_leading_dot(
    dot_span: Span,
    description: impl Into<String>,
    safety: RepairSafety,
) -> RepairOption {
    RepairOption::single(dot_span, "", description).with_safety(safety)
}

/// Builds a repair inserting a leading `.` at `insert_at` (zero-width span before name).
#[must_use]
pub fn repair_insert_leading_dot(
    insert_at: Span,
    description: impl Into<String>,
    safety: RepairSafety,
) -> RepairOption {
    RepairOption::single(insert_at, ".", description).with_safety(safety)
}

/// Builds a multi-edit repair moving `.` from a state update `.x' = ...;` onto `initial .x`.
#[must_use]
pub fn repair_move_dot_to_initial(
    dot_span: Span,
    init_name_start: Span,
    name: &str,
) -> RepairOption {
    RepairOption::multi(
        format!("move `.` exposure onto `initial .{name}`"),
        vec![
            TextEdit {
                span: init_name_start,
                replacement: ".".to_owned(),
            },
            TextEdit {
                span: dot_span,
                replacement: String::new(),
            },
        ],
    )
    .with_safety(RepairSafety::BehaviorPreserving)
}

/// Builds the two targeted repairs for a missing `;` before `.x = ...;`:
/// (1) insert `;` before `.`, or (2) replace `=` with `==`.
#[must_use]
pub fn repairs_missing_semi_before_dot_bind(dot_start: Span, eq_span: Span) -> [RepairOption; 2] {
    [
        RepairOption::single(
            dot_start,
            "; ",
            "insert `;` to terminate the preceding expression before dot-exposed binding",
        )
        .with_safety(RepairSafety::BehaviorPreserving),
        RepairOption::single(eq_span, "==", "replace `=` with equality comparison `==`")
            .with_safety(RepairSafety::LocalControlOrFallback),
    ]
}

/// Builds the closed repair menu for `E_IF_THEN_MISSING_ELSE`:
/// (1) add an explicit `else` branch, or (2) convert to a one-armed braced block `if`.
#[must_use]
pub fn repairs_if_then_missing_else(
    insert_else_at: Span,
    then_to_body_open: Span,
    body_end: Span,
) -> [RepairOption; 2] {
    [
        RepairOption::single(
            insert_else_at,
            " else {}",
            "add a matching `else` branch to expression-form `if`",
        )
        .with_safety(RepairSafety::LocalControlOrFallback),
        RepairOption::multi(
            "switch to braced one-armed statement form `if cond { ... }`",
            vec![
                TextEdit {
                    span: then_to_body_open,
                    replacement: "{ ".to_owned(),
                },
                TextEdit {
                    span: body_end,
                    replacement: "; }".to_owned(),
                },
            ],
        )
        .with_safety(RepairSafety::BehaviorPreserving),
    ]
}

/// Builds a repair wrapping a bare `if` expression arm in `{ ... }` for braced-block symmetry.
#[must_use]
pub fn repair_wrap_arm_in_braces(arm_start: Span, arm_end: Span) -> RepairOption {
    RepairOption::multi(
        "wrap expression branch in `{ ... }` to match braced `if` form",
        vec![
            TextEdit {
                span: arm_start,
                replacement: "{ ".to_owned(),
            },
            TextEdit {
                span: arm_end,
                replacement: " }".to_owned(),
            },
        ],
    )
    .with_safety(RepairSafety::FormatOnly)
}

/// Builds a repair removing a redundant no-op loop self-assignment `x' = x;`.
#[must_use]
pub fn repair_remove_redundant_self_next_assign(stmt_span: Span, name: &str) -> RepairOption {
    RepairOption::single(
        stmt_span,
        "",
        format!("remove redundant `{name}' = {name};` (unwritten loop variables carry forward automatically)"),
    )
    .with_safety(RepairSafety::BehaviorPreserving)
}

/// Builds a repair discarding an unused expression statement with explicit `_ = `.
#[must_use]
pub fn repair_discard_unused_expr(expr_start: Span) -> RepairOption {
    RepairOption::single(
        expr_start,
        "_ = ",
        "discard computed value explicitly with `_ = ...;`",
    )
    .with_safety(RepairSafety::BehaviorPreserving)
}
