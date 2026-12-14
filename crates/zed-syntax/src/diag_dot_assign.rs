//! Diagnostic conversion and verified surface repair menus for default-local /
//! dot-exposed block syntax and brace-less `if..then..else` errors.

#![forbid(unsafe_code)]

use zed_span::Span;

use crate::diag::{
    SyntaxDiag, SyntaxEdit, SyntaxLabel, SyntaxRepair, SyntaxRepairSafety, SyntaxSeverity,
};
use crate::error::{MixedIfRepair, SyntaxError};

fn dot_err(
    code: &'static str,
    err: &SyntaxError,
    span: Span,
    msg: impl Into<String>,
    note: &'static str,
    repairs: Vec<SyntaxRepair>,
) -> SyntaxDiag {
    SyntaxDiag {
        code,
        severity: SyntaxSeverity::Error,
        headline: err.to_string(),
        labels: vec![SyntaxLabel::primary(span, msg)],
        notes: vec![note.to_owned()],
        repairs,
    }
}

/// Converts a dot-assign or `if..then..else` [`SyntaxError`] into a rich [`SyntaxDiag`],
/// returning `None` for unrelated error variants.
#[must_use]
pub(crate) fn dot_assign_error_to_diag(err: &SyntaxError) -> Option<SyntaxDiag> {
    match err {
        SyntaxError::RetiredLocalBinding {
            delete_span, span, ..
        } => Some(dot_err(
            "E_RETIRED_LOCAL_BINDING",
            err,
            *span,
            "remove retired `local` keyword inside block",
            "bindings inside blocks are local by default; use `.name = expr;` to expose a field",
            vec![
                SyntaxRepair::single("remove `local` prefix", *delete_span, "")
                    .with_safety(SyntaxRepairSafety::BehaviorPreserving),
            ],
        )),
        SyntaxError::TopLevelDotBinding { dot_span, span } => Some(dot_err(
            "E_TOP_LEVEL_DOT_BINDING",
            err,
            *span,
            "leading `.` is not allowed at unit top-level",
            "top-level declarations are public by default; remove `.` (or use `local` to keep private)",
            vec![
                SyntaxRepair::single("remove leading `.`", *dot_span, "")
                    .with_safety(SyntaxRepairSafety::BehaviorPreserving),
            ],
        )),
        SyntaxError::DotWildcard { dot_span, span } => Some(dot_err(
            "E_DOT_WILDCARD",
            err,
            *span,
            "wildcard `_` cannot be dot-exposed",
            "remove `.` to discard the value with `_`",
            vec![
                SyntaxRepair::single("remove leading `.` from `._`", *dot_span, "")
                    .with_safety(SyntaxRepairSafety::BehaviorPreserving),
            ],
        )),
        SyntaxError::RedundantDotExposure {
            outer_dot_span,
            inner_dot_span,
            span,
        } => Some(redundant_dot_diag(
            err,
            *outer_dot_span,
            *inner_dot_span,
            *span,
        )),
        SyntaxError::EmptyDotExposure { dot_span, span } => Some(dot_err(
            "E_EMPTY_DOT_EXPOSURE",
            err,
            *span,
            "whole-group `.` exposes zero named targets",
            "at least one non-wildcard target is required for whole-group dot exposure",
            vec![
                SyntaxRepair::single("remove leading `.`", *dot_span, "")
                    .with_safety(SyntaxRepairSafety::BehaviorPreserving),
            ],
        )),
        SyntaxError::BareElse {
            else_span,
            insert_pat_at,
            span,
        } => Some(bare_else_diag(err, *else_span, *insert_pat_at, *span)),
        SyntaxError::HalfNamedArrow { span } => Some(half_named_arrow_diag(err, *span)),
        SyntaxError::ChainedElse { else_span, span } => {
            Some(chained_else_diag(err, *else_span, *span))
        }
        _ => dot_assign_error_to_diag_rest(err),
    }
}

fn redundant_dot_diag(
    err: &SyntaxError,
    outer_dot_span: Span,
    inner_dot_span: Span,
    span: Span,
) -> SyntaxDiag {
    dot_err(
        "E_REDUNDANT_DOT_EXPOSURE",
        err,
        span,
        "redundant inner `.` inside whole-group dot-exposed destructuring",
        "keep either whole-group `.(...)` / `.{...}` or per-element `.` markers, not both",
        vec![
            SyntaxRepair::single("remove redundant inner `.`", inner_dot_span, "")
                .with_safety(SyntaxRepairSafety::FormatOnly),
            SyntaxRepair::single(
                "remove outer whole-group `.` and expose per element",
                outer_dot_span,
                "",
            )
            .with_safety(SyntaxRepairSafety::FormatOnly),
        ],
    )
}

fn half_named_arrow_diag(err: &SyntaxError, span: Span) -> SyntaxDiag {
    dot_err(
        "E_HALF_NAMED_ARROW",
        err,
        span,
        "arrow type mixes named and unnamed parameters",
        "name every parameter `(a: T, b: U) -> R` or leave every parameter unnamed `(T, U) -> R`",
        Vec::new(),
    )
}

fn chained_else_diag(err: &SyntaxError, else_span: Span, span: Span) -> SyntaxDiag {
    let mut diag = dot_err(
        "E_SYNTAX_CHAINED_ELSE",
        err,
        span,
        "extra `else` clause on the same expression; combine failure arms into one `else`",
        "write `e else #a -> ..., #b -> ...` (or `e else { #a -> ..., #b -> ... }` inside a `match` arm)",
        Vec::new(),
    );
    if else_span != span {
        diag.labels.push(SyntaxLabel::secondary(
            else_span,
            "chained `else` keyword here",
        ));
    }
    diag
}

fn dot_assign_error_to_diag_rest(err: &SyntaxError) -> Option<SyntaxDiag> {
    match err {
        SyntaxError::LeadingDotExpr { dot_span, span } => Some(dot_err(
            "E_LEADING_DOT_EXPR",
            err,
            *span,
            "leading `.` is only valid on block-binding LHS targets",
            "read exposed variables inside the same block using their un-dotted name",
            vec![
                SyntaxRepair::single("remove leading `.`", *dot_span, "")
                    .with_safety(SyntaxRepairSafety::BehaviorPreserving),
            ],
        )),
        SyntaxError::DotOnStateUpdate {
            dot_span,
            name,
            init_name_start,
            span,
        } => Some(dot_on_state_update_diag(
            err,
            *dot_span,
            name,
            *init_name_start,
            *span,
        )),
        SyntaxError::MixedIfBranchForm { span, repair } => Some(mixed_if_diag(err, *span, repair)),
        SyntaxError::IfThenMissingElse {
            insert_else_at,
            then_to_body_open,
            body_end,
            span,
        } => Some(dot_err(
            "E_IF_THEN_MISSING_ELSE",
            err,
            *span,
            "brace-less `if ... then` requires an `else` branch",
            "add `else <expr>` for an expression-form `if`, or use `if cond { ... };` for a one-armed statement",
            vec![
                SyntaxRepair::single("add missing `else` branch", *insert_else_at, " else {}")
                    .with_safety(SyntaxRepairSafety::LocalControlOrFallback),
                SyntaxRepair::multi(
                    "convert to braced one-armed statement `if cond { ... }`",
                    vec![
                        SyntaxEdit {
                            span: *then_to_body_open,
                            replacement: "{ ".to_owned(),
                        },
                        SyntaxEdit {
                            span: *body_end,
                            replacement: "; }".to_owned(),
                        },
                    ],
                )
                .with_safety(SyntaxRepairSafety::BehaviorPreserving),
            ],
        )),
        SyntaxError::MissingSemiBeforeDotBind {
            dot_start,
            eq_span,
            span,
        } => Some(dot_err(
            "E_SYN_UNEXPECTED_TOKEN",
            err,
            *span,
            "unexpected `=` after member access; missing `;` before dot-exposed binding?",
            "terminate the preceding expression with `;` before `.name = value;`, or use `==` for equality",
            vec![
                SyntaxRepair::single(
                    "insert `;` before `.` to start a dot-exposed binding",
                    *dot_start,
                    "; ",
                )
                .with_safety(SyntaxRepairSafety::BehaviorPreserving),
                SyntaxRepair::single("replace `=` with `==`", *eq_span, "==")
                    .with_safety(SyntaxRepairSafety::LocalControlOrFallback),
            ],
        )),
        _ => None,
    }
}

fn bare_else_diag(
    err: &SyntaxError,
    else_span: Span,
    insert_pat_at: Span,
    span: Span,
) -> SyntaxDiag {
    let lead = if else_span.end == insert_pat_at.start {
        " "
    } else {
        ""
    };
    dot_err(
        "E_SYN_BARE_ELSE",
        err,
        span,
        "add an explicit failure-atom pattern (`_ ->` or `#atom ->`) after `else`",
        "bare `e else d` is forbidden; write `e else _ -> d` to catch all failure atoms or `e else #atom -> d` for a specific atom",
        vec![
            SyntaxRepair::single(
                "insert wildcard pattern `_ -> ` to catch all failure atoms",
                insert_pat_at,
                format!("{lead}_ -> "),
            )
            .with_safety(SyntaxRepairSafety::BehaviorPreserving),
            SyntaxRepair::single(
                "insert explicit failure-atom pattern `#atom -> `",
                insert_pat_at,
                format!("{lead}#atom -> "),
            )
            .with_safety(SyntaxRepairSafety::LocalControlOrFallback),
        ],
    )
}

fn dot_on_state_update_diag(
    err: &SyntaxError,
    dot_span: Span,
    name: &str,
    init_name_start: Option<Span>,
    span: Span,
) -> SyntaxDiag {
    let mut repairs = Vec::new();
    if let Some(init_at) = init_name_start {
        repairs.push(
            SyntaxRepair::multi(
                format!("move `.` exposure onto `initial .{name}`"),
                vec![
                    SyntaxEdit {
                        span: init_at,
                        replacement: ".".to_owned(),
                    },
                    SyntaxEdit {
                        span: dot_span,
                        replacement: String::new(),
                    },
                ],
            )
            .with_safety(SyntaxRepairSafety::BehaviorPreserving),
        );
    }
    repairs.push(
        SyntaxRepair::single("remove leading `.`", dot_span, "")
            .with_safety(SyntaxRepairSafety::BehaviorPreserving),
    );
    dot_err(
        "E_DOT_ON_STATE_UPDATE",
        err,
        span,
        "cannot place `.` on a next-state update or frame boundary",
        "declare loop field exposure on `initial .name = ...;` rather than on `name' = ...;`",
        repairs,
    )
}

fn mixed_if_diag(err: &SyntaxError, span: Span, repair: &MixedIfRepair) -> SyntaxDiag {
    let repairs = match *repair {
        MixedIfRepair::WrapExprInBraces { arm_start, arm_end } => vec![
            SyntaxRepair::multi(
                "wrap expression branch in `{ ... }` to match braced `if` form",
                vec![
                    SyntaxEdit {
                        span: arm_start,
                        replacement: "{ ".to_owned(),
                    },
                    SyntaxEdit {
                        span: arm_end,
                        replacement: " }".to_owned(),
                    },
                ],
            )
            .with_safety(SyntaxRepairSafety::FormatOnly),
        ],
        MixedIfRepair::SwitchThenToBlock { then_delete_span } => vec![
            SyntaxRepair::single(
                "remove `then` to use braced block form across all branches",
                then_delete_span,
                "",
            )
            .with_safety(SyntaxRepairSafety::FormatOnly),
        ],
        MixedIfRepair::InsertThenBeforeBlock { block_start } => vec![
            SyntaxRepair::single(
                "insert `then ` and replace block with a single expression",
                block_start,
                "then ",
            )
            .with_safety(SyntaxRepairSafety::FormatOnly),
        ],
    };
    dot_err(
        "E_MIXED_IF_BRANCH_FORM",
        err,
        span,
        "mixed brace-less `then` and braced `{ ... }` branches in `if..else`",
        "every branch in an `if..else` chain must either use `then <expr>` or braced `{ ... }` blocks",
        repairs,
    )
}
