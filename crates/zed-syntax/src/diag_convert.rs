//! Conversion from [`SyntaxError`] to structured [`SyntaxDiag`] records.

use zed_span::Span;

use crate::diag::{SyntaxDiag, SyntaxLabel, SyntaxRepair, SyntaxRepairSafety, SyntaxSeverity};
use crate::error::{SyntaxError, format_diag_char};

fn primary_err(
    code: &'static str,
    err: &SyntaxError,
    span: Span,
    msg: impl Into<String>,
    note: Option<&str>,
    repairs: Vec<SyntaxRepair>,
) -> SyntaxDiag {
    SyntaxDiag {
        code,
        severity: SyntaxSeverity::Error,
        headline: err.to_string(),
        labels: vec![SyntaxLabel::primary(span, msg)],
        notes: note.map(|n| vec![n.to_owned()]).unwrap_or_default(),
        repairs,
    }
}

/// Converts a single [`SyntaxError`] into a rich [`SyntaxDiag`].
#[must_use]
pub fn syntax_error_to_diag(err: &SyntaxError) -> SyntaxDiag {
    match err {
        SyntaxError::UnclosedDelimiter {
            open,
            close,
            open_span,
            span,
        } => {
            let mut doc = primary_err(
                "E_SYN_UNCLOSED_DELIMITER",
                err,
                *span,
                format!("expected `{close}` here"),
                Some(&format!("match `{open}` with closing `{close}`")),
                vec![SyntaxRepair::single(
                    format!("insert missing `{close}`"),
                    Span::new(span.file, span.start, span.start),
                    *close,
                )],
            );
            doc.labels.push(SyntaxLabel::secondary(
                *open_span,
                format!("unclosed `{open}` opened here"),
            ));
            doc
        }
        SyntaxError::UnexpectedToken {
            expected,
            found,
            span,
        } => unexpected_token_diag(err, expected, found, *span),
        SyntaxError::BlockInHead { .. }
        | SyntaxError::DisplayInBody { .. }
        | SyntaxError::MixedDisplayEntries { .. } => brace_error_to_diag(err),
        SyntaxError::NestingTooDeep { limit, span } => primary_err(
            "E_SYN_NESTING_TOO_DEEP",
            err,
            *span,
            format!("nesting exceeds maximum depth of {limit}"),
            Some("extract deeply nested subexpressions into named bindings"),
            Vec::new(),
        ),
        SyntaxError::NonAssociativeOp { op, span } => primary_err(
            "E_SYN_NON_ASSOCIATIVE",
            err,
            *span,
            format!("`{op}` cannot be chained without parentheses"),
            Some("parenthesize explicitly, e.g. `(a == b) == c` or `(a < b) && (b < c)`"),
            Vec::new(),
        ),
        SyntaxError::UnexpectedChar { ch, span } => {
            let shown = format_diag_char(*ch);
            primary_err(
                "E_LEX_UNEXPECTED_CHAR",
                err,
                *span,
                format!("unexpected character `{shown}`"),
                Some("remove or escape this character"),
                vec![
                    SyntaxRepair::single(format!("remove unexpected `{shown}`"), *span, "")
                        .with_safety(SyntaxRepairSafety::BehaviorPreserving),
                ],
            )
        }
        _ => gen_error_to_diag(err),
    }
}

fn gen_error_to_diag(err: &SyntaxError) -> SyntaxDiag {
    match err {
        SyntaxError::WildcardInInitial { span } => primary_err(
            "E_SYN_WILDCARD_INITIAL",
            err,
            *span,
            "replace `_` with a named generation variable",
            Some("every `initial` target must name a generation variable updated by the loop"),
            Vec::new(),
        ),
        SyntaxError::LocalInitial { span, delete_span } => gen_delete_diag(
            err,
            *span,
            *delete_span,
            GenDeleteText {
                code: "E_SYN_LOCAL_INITIAL",
                label: "`local` cannot precede `initial`",
                note: "mark the primed update `local x' = ...;` to hide a generation variable from frames",
                repair_title: "remove `local` prefix",
            },
        ),
        SyntaxError::CarryForwardOnKeyedInitial { span, delete_span } => gen_delete_diag(
            err,
            *span,
            *delete_span,
            GenDeleteText {
                code: "E_SYN_CARRY_FORWARD_KEYED",
                label: "`with carryForward` is forbidden on keyed or frame-boundary `initial` declarations",
                note: "use `with carryForward` only on unkeyed `initial x = e;` or `initial x: T = e;`",
                repair_title: "remove `with carryForward`",
            },
        ),
        SyntaxError::BreakWithValue { span, delete_span } => gen_delete_diag(
            err,
            *span,
            *delete_span,
            GenDeleteText {
                code: "E_SYN_BREAK_VALUE",
                label: "remove this value expression after `break`",
                note: "`break;` terminates the innermost `loop` or `for` without producing a value",
                repair_title: "remove value expression from `break;`",
            },
        ),
        _ => hygiene_error_to_diag(err),
    }
}

fn wrap_span_repair(
    span: Span,
    title: impl Into<String>,
    prefix: &str,
    suffix: &str,
) -> SyntaxRepair {
    let open = Span::new(span.file, span.start, span.start);
    let close = Span::new(span.file, span.end, span.end);
    SyntaxRepair {
        title: title.into(),
        edits: vec![
            crate::diag::SyntaxEdit {
                span: open,
                replacement: prefix.to_owned(),
            },
            crate::diag::SyntaxEdit {
                span: close,
                replacement: suffix.to_owned(),
            },
        ],
        safety: SyntaxRepairSafety::BehaviorPreserving,
    }
}

fn brace_error_to_diag(err: &SyntaxError) -> SyntaxDiag {
    match err {
        SyntaxError::BlockInHead { span } => primary_err(
            "E_SYN_BLOCK_IN_HEAD",
            err,
            *span,
            "wrap block expression in parentheses when used inside a condition or head",
            Some(
                "braces in `if`/`match`/`for` heads parse only as displays; wrap blocks as `({ ... })`",
            ),
            vec![wrap_span_repair(
                *span,
                "parenthesize block expression",
                "(",
                ")",
            )],
        ),
        SyntaxError::DisplayInBody {
            span,
            wrap_in_block,
            lambda_span,
        } => {
            if let Some(inner) = lambda_span {
                primary_err(
                    "E_SYN_DISPLAY_IN_BODY",
                    err,
                    *span,
                    "bare lambda directly in body position must be parenthesized",
                    Some("parenthesize the lambda expression inside the block as `{ (x -> x) }`"),
                    vec![wrap_span_repair(
                        *inner,
                        "parenthesize lambda inside block `{ (x -> x) }`",
                        "(",
                        ")",
                    )],
                )
            } else {
                let (prefix, suffix, title) = if *wrap_in_block {
                    (
                        "{ (",
                        ") }",
                        "wrap display literal inside a block `{ ({ ... }) }`",
                    )
                } else {
                    ("(", ")", "parenthesize display literal `({ ... })`")
                };
                primary_err(
                    "E_SYN_DISPLAY_IN_BODY",
                    err,
                    *span,
                    "braces directly in body position always begin a block",
                    Some(
                        "wrap record, set, or map displays in parentheses `({ ... })` in body position",
                    ),
                    vec![wrap_span_repair(*span, title, prefix, suffix)],
                )
            }
        }
        _ => primary_err(
            "E_SYN_MIXED_DISPLAY",
            err,
            err.span(),
            "cannot mix map `k -> v` entries with bare set elements in one `{ ... }` display",
            Some("use `{ k -> v, ... }` for maps or `{ x, ... }` for sets"),
            Vec::new(),
        ),
    }
}

struct GenDeleteText {
    code: &'static str,
    label: &'static str,
    note: &'static str,
    repair_title: &'static str,
}

fn gen_delete_diag(
    err: &SyntaxError,
    span: Span,
    delete_span: Span,
    text: GenDeleteText,
) -> SyntaxDiag {
    primary_err(
        text.code,
        err,
        span,
        text.label,
        Some(text.note),
        vec![
            SyntaxRepair::single(text.repair_title, delete_span, "")
                .with_safety(SyntaxRepairSafety::BehaviorPreserving),
        ],
    )
}

fn hygiene_error_to_diag(err: &SyntaxError) -> SyntaxDiag {
    match err {
        SyntaxError::ForbiddenBidiChar { ch, span } => primary_err(
            "E_LEX_BIDI_CHAR",
            err,
            *span,
            format!("forbidden bidi control U+{:04X}", *ch as u32),
            Some("Unicode bidirectional control characters are forbidden in Zed source files"),
            vec![SyntaxRepair::single(
                "remove bidirectional control character",
                *span,
                "",
            )],
        ),
        SyntaxError::ForbiddenBom { span } => primary_err(
            "E_LEX_FORBIDDEN_BOM",
            err,
            *span,
            "remove leading UTF-8 BOM (U+FEFF)",
            Some("Zed source files must be UTF-8 without a byte order mark"),
            vec![SyntaxRepair::single("remove leading UTF-8 BOM", *span, "")],
        ),
        SyntaxError::NonNfcSource { span } => primary_err(
            "E_LEX_NON_NFC",
            err,
            *span,
            "sequence is not in Unicode NFC form",
            Some("normalize source files to Unicode Normalization Form C (NFC) before compiling"),
            Vec::new(),
        ),
        SyntaxError::SourceTooLarge { len, span } => primary_err(
            "E_LEX_SOURCE_TOO_LARGE",
            err,
            *span,
            format!("file is {len} bytes (maximum is {} bytes)", u32::MAX),
            Some("split oversized source files into smaller modules"),
            Vec::new(),
        ),
        _ => lex_error_to_diag(err),
    }
}

fn unexpected_token_diag(
    err: &SyntaxError,
    expected: &'static str,
    found: &str,
    span: Span,
) -> SyntaxDiag {
    let mut repairs = Vec::new();
    let insert_at = Span::new(span.file, span.start, span.start);
    if expected == ";" {
        repairs.push(SyntaxRepair::single("insert missing `;`", insert_at, ";"));
    } else if expected == "->" {
        repairs.push(SyntaxRepair::single(
            "insert missing `->`",
            insert_at,
            " -> ",
        ));
    }
    primary_err(
        "E_SYN_UNEXPECTED_TOKEN",
        err,
        span,
        format!("expected {expected}, found `{found}`"),
        None,
        repairs,
    )
}

fn lex_error_to_diag(err: &SyntaxError) -> SyntaxDiag {
    match err {
        SyntaxError::UnterminatedString { repair, span } => {
            let repairs = repair
                .as_ref()
                .map(|close| {
                    vec![SyntaxRepair::single(
                        format!("insert closing `{close}`"),
                        Span::new(span.file, span.end, span.end),
                        close,
                    )]
                })
                .unwrap_or_default();
            primary_err(
                "E_LEX_UNTERMINATED_STRING",
                err,
                *span,
                "string literal is not closed before end of line or file",
                Some("close single-line strings with `\"`, or use `\"\"\"` for multi-line strings"),
                repairs,
            )
        }
        SyntaxError::UnterminatedBlockComment {
            unclosed_depth,
            span,
        } => unterminated_comment_diag(err, *unclosed_depth, *span),
        SyntaxError::InvalidStringIndent { reason, span } => primary_err(
            "E_LEX_INVALID_STRING_INDENT",
            err,
            *span,
            *reason,
            Some(
                "every non-blank line outside interpolation holes in a dedented `\"\"\"...\"\"\"` literal must start with the closing delimiter's exact whitespace prefix",
            ),
            Vec::new(),
        ),
        SyntaxError::InvalidEscape { reason, span } => primary_err(
            "E_LEX_INVALID_ESCAPE",
            err,
            *span,
            *reason,
            Some("valid escapes are \\n, \\t, \\r, \\0, \\\\, \\\", \\$, and \\u{HEX}"),
            Vec::new(),
        ),
        SyntaxError::InvalidNumber {
            reason,
            repair,
            span,
        } => invalid_number_diag(err, reason, repair.as_deref(), *span),
        SyntaxError::InvalidInfix { reason, span } => primary_err(
            "E_LEX_INVALID_INFIX",
            err,
            *span,
            *reason,
            Some("infix operators wrap a single non-keyword identifier as `~name~`"),
            Vec::new(),
        ),
        _ => primary_err(
            "E_LEX_INVALID_ATOM",
            err,
            err.span(),
            "expected atom name after `#`",
            Some("atoms have the form `#name` or wildcard `#_`"),
            Vec::new(),
        ),
    }
}

fn unterminated_comment_diag(err: &SyntaxError, unclosed_depth: u32, span: Span) -> SyntaxDiag {
    let repairs = if unclosed_depth == 1 {
        vec![SyntaxRepair::single(
            "close block comment with `*/`",
            Span::new(span.file, span.end, span.end),
            " */",
        )]
    } else if unclosed_depth > 1 {
        let closing = " */".repeat(unclosed_depth as usize);
        vec![SyntaxRepair::single(
            format!("close {unclosed_depth} nested block comments with `*/`"),
            Span::new(span.file, span.end, span.end),
            closing,
        )]
    } else {
        Vec::new()
    };
    primary_err(
        "E_LEX_UNTERMINATED_COMMENT",
        err,
        span,
        "block comment starts here",
        Some("Zed block comments nest; every `/*` needs a matching `*/`"),
        repairs,
    )
}

fn invalid_number_diag(
    err: &SyntaxError,
    reason: &'static str,
    repair: Option<&str>,
    span: Span,
) -> SyntaxDiag {
    let repairs = repair
        .map(|fixed| {
            vec![
                SyntaxRepair::single(format!("replace with `{fixed}`"), span, fixed)
                    .with_safety(SyntaxRepairSafety::BehaviorPreserving),
            ]
        })
        .unwrap_or_default();
    primary_err(
        "E_LEX_INVALID_NUMBER",
        err,
        span,
        reason,
        Some(
            "decimal numbers forbid leading zeros; float suffixes (`f16`, `bf16`, `f32`, `f64`) require a decimal point or exponent",
        ),
        repairs,
    )
}

/// Converts a slice of [`SyntaxError`]s into deterministically source-ordered,
/// deduplicated [`SyntaxDiag`]s.
#[must_use]
pub fn syntax_errors_to_diags(errors: &[SyntaxError]) -> Vec<SyntaxDiag> {
    let mut diags: Vec<SyntaxDiag> = errors.iter().map(syntax_error_to_diag).collect();
    diags.sort_by(|a, b| {
        a.primary_span()
            .cmp(&b.primary_span())
            .then_with(|| a.cmp(b))
    });
    diags.dedup();
    diags
}
