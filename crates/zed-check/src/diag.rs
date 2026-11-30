//! Structured `zed-diag::DiagDoc` constructors using canonical `zed-types::TyDoc`
//! formatting and subtype diffs (zero Unicode sentinel protocols).

use zed_diag::{DerivationStep, DiagDoc, Label, RepairOption, Severity};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::{TypeArena, TypeId, TypeRefusal, format_type, format_type_diff};

/// Stable diagnostic code: type mismatch between expected and found types.
pub const E_TYPE_MISMATCH: &str = "E_TYPE_MISMATCH";
/// Stable diagnostic code: function return body fails declared return type.
pub const E_RETURN_TYPE_MISMATCH: &str = "E_RETURN_TYPE_MISMATCH";
/// Stable diagnostic code: fallible atom escapes without `else` handler or return signature.
pub const E_UNHANDLED_FAILURE: &str = "E_UNHANDLED_FAILURE";
/// Stable diagnostic code: unbound identifier reference.
pub const E_UNBOUND: &str = "E_UNBOUND";
/// Stable diagnostic code: unknown or cyclic type reference.
pub const E_UNKNOWN_TYPE: &str = "E_UNKNOWN_TYPE";
/// Stable diagnostic code: invalid or inverted refinement range bound.
pub const E_INVALID_RANGE: &str = "E_INVALID_RANGE";
/// Stable diagnostic code: call target is not callable.
pub const E_NOT_CALLABLE: &str = "E_NOT_CALLABLE";
/// Stable diagnostic code: wrong argument count in call.
pub const E_ARITY_MISMATCH: &str = "E_ARITY_MISMATCH";
/// Stable diagnostic code: no overload candidate matches call arguments.
pub const E_NO_MATCHING_OVERLOAD: &str = "E_NO_MATCHING_OVERLOAD";
/// Stable diagnostic code: multiple equally specific overloads match call arguments.
pub const E_AMBIGUOUS_CALL: &str = "E_AMBIGUOUS_CALL";
/// Stable diagnostic code: two incomparable overloads overlap with no disambiguating specialization.
pub const E_OVERLOAD_OVERLAP: &str = "E_OVERLOAD_OVERLAP";
/// Stable diagnostic code: unknown or missing field on a structural record or struct.
pub const E_UNKNOWN_FIELD: &str = "E_UNKNOWN_FIELD";
/// Stable diagnostic code: duplicate field name or conflicting path in a struct, record, or `with`.
pub const E_DUPLICATE_FIELD: &str = "E_DUPLICATE_FIELD";
/// Stable diagnostic code: missing required field in a struct constructor call.
pub const E_MISSING_FIELD: &str = "E_MISSING_FIELD";
/// Stable diagnostic code: positional argument passed to a named-only struct constructor.
pub const E_POSITIONAL_CTOR: &str = "E_POSITIONAL_CTOR";
/// Stable diagnostic code: unparenthesized arithmetic/prefix operand adjacent to an infix `~op~` call.
pub const E_INFIX_PRECEDENCE: &str = "E_INFIX_PRECEDENCE";
/// Stable diagnostic code: operator applied to incompatible operand types.
pub const E_INVALID_OPERATOR: &str = "E_INVALID_OPERATOR";
/// Stable diagnostic code: `@ensure` / `@invariant` / `@checked` predicate is not `bool`.
pub const E_CONTRACT_NOT_BOOL: &str = "E_CONTRACT_NOT_BOOL";
/// Stable diagnostic code: structural type-system refusal from `zed-types`.
pub const E_TYPE_REFUSAL: &str = "E_TYPE_REFUSAL";
/// Stable diagnostic code: unreachable `else` handler arm (no matching failure atom).
pub const W_UNREACHABLE_HANDLER: &str = "W_UNREACHABLE_HANDLER";

/// Parameters for [`type_mismatch_diag`].
pub struct MismatchDiag<'a> {
    /// Stable diagnostic code (`E_TYPE_MISMATCH`, `E_RETURN_TYPE_MISMATCH`, etc.).
    pub code: &'static str,
    /// Primary source span where the mismatched value occurred.
    pub span: Span,
    /// Expected semantic type.
    pub expected: TypeId,
    /// Synthesized actual semantic type.
    pub found: TypeId,
    /// Human-readable context phrase.
    pub context: &'a str,
    /// Optional span of the type annotation that supplied `expected`.
    pub expected_span: Option<Span>,
    /// Verified surface repairs to attach.
    pub repairs: Vec<RepairOption>,
}

/// Builds a type-mismatch diagnostic with canonical `TyDoc` formatting, subtype
/// diff derivation steps, and optional verified repairs.
#[must_use]
pub fn type_mismatch_diag(
    arena: &TypeArena,
    interner: &Interner,
    info: MismatchDiag<'_>,
) -> DiagDoc {
    let diff = format_type_diff(arena, interner, info.expected, info.found);
    let headline = format!(
        "{}: expected `{}`, found `{}`",
        info.context, diff.expected, diff.found
    );
    let mut doc = DiagDoc {
        code: info.code.into(),
        severity: Severity::Error,
        headline,
        labels: vec![Label::primary(
            info.span,
            format!("found `{}` here", diff.found),
        )],
        derivation: vec![DerivationStep::new(Some(info.span), diff.summary())],
        notes: Vec::new(),
        repairs: info.repairs,
    };
    if let Some(exp_sp) = info.expected_span {
        doc.labels.push(Label::secondary(
            exp_sp,
            format!("expected `{}` from this annotation", diff.expected),
        ));
    }
    doc
}

/// Parameters for [`unhandled_failure_diag`].
pub struct UnhandledFailureDiag<'a> {
    /// Primary source span of the fallible expression.
    pub span: Span,
    /// Enclosing expected type that rejects the failure atom(s).
    pub expected: TypeId,
    /// Full synthesized type carrying the unhandled failure atom(s).
    pub found: TypeId,
    /// Escaping failure atom tags.
    pub unhandled_tags: &'a [SymId],
    /// Optional span of the enclosing type annotation.
    pub expected_span: Option<Span>,
    /// Verified surface repairs to attach.
    pub repairs: Vec<RepairOption>,
}

/// Builds an unhandled-failure diagnostic explaining which atom(s) escaped and
/// offering verified surface repairs (`else #atom -> ...`, guard, or widened return).
#[must_use]
pub fn unhandled_failure_diag(
    arena: &TypeArena,
    interner: &Interner,
    info: UnhandledFailureDiag<'_>,
) -> DiagDoc {
    let tag_names: Vec<String> = info
        .unhandled_tags
        .iter()
        .map(|&s| format!("#{}", interner.resolve(s).unwrap_or("?")))
        .collect();
    let tag_list = tag_names.join(" | ");
    let exp_s = format_type(arena, interner, info.expected);
    let found_s = format_type(arena, interner, info.found);
    let headline = format!("unhandled failure {tag_list}: expected `{exp_s}`, found `{found_s}`");
    let mut doc = DiagDoc {
        code: E_UNHANDLED_FAILURE.into(),
        severity: Severity::Error,
        headline,
        labels: vec![Label::primary(
            info.span,
            format!("may evaluate to {tag_list} here"),
        )],
        derivation: vec![
            DerivationStep::new(
                Some(info.span),
                format!("expression synthesizes `{found_s}` carrying unhandled {tag_list}"),
            ),
            DerivationStep::new(
                info.expected_span,
                format!("enclosing expectation `{exp_s}` does not accept {tag_list}"),
            ),
        ],
        notes: vec![format!(
            "handle {tag_list} with `else {} -> <fallback>`, prove the failure impossible, or widen the return type",
            tag_names.first().map_or("#atom", String::as_str)
        )],
        repairs: info.repairs,
    };
    if let Some(exp_sp) = info.expected_span {
        doc.labels
            .push(Label::secondary(exp_sp, format!("expected `{exp_s}` here")));
    }
    doc
}

/// Builds an invalid-operator diagnostic with operand types formatted via `TyDoc`.
#[must_use]
pub fn invalid_op_diag(
    arena: &TypeArena,
    interner: &Interner,
    span: Span,
    op_name: &str,
    operand_tys: &[TypeId],
    reason: &str,
) -> DiagDoc {
    let rendered: Vec<String> = operand_tys
        .iter()
        .map(|&t| format!("`{}`", format_type(arena, interner, t)))
        .collect();
    let headline = format!(
        "operator `{op_name}` cannot be applied to {}",
        rendered.join(" and ")
    );
    DiagDoc::error(E_INVALID_OPERATOR, span, headline).with_note(reason)
}

/// Builds a no-matching-overload diagnostic listing every candidate failure reason.
#[must_use]
pub fn no_matching_overload_diag(
    span: Span,
    callee_name: &str,
    arg_summary: &str,
    candidate_notes: Vec<(Span, String)>,
) -> DiagDoc {
    let headline = format!("no matching overload for `{callee_name}({arg_summary})`");
    let mut doc = DiagDoc::error(E_NO_MATCHING_OVERLOAD, span, headline);
    for (cand_span, note) in candidate_notes {
        doc.derivation
            .push(DerivationStep::new(Some(cand_span), note));
    }
    doc
}

/// Builds an ambiguous-call diagnostic listing every equally specific matching
/// candidate with optional verified surface repairs.
#[must_use]
pub fn ambiguous_call_diag(
    span: Span,
    callee_name: &str,
    arg_summary: &str,
    matches: Vec<(Span, String)>,
) -> DiagDoc {
    ambiguous_call_diag_with_repairs(span, callee_name, arg_summary, matches, Vec::new())
}

/// Builds an ambiguous-call diagnostic with verified closed repair options.
#[must_use]
pub fn ambiguous_call_diag_with_repairs(
    span: Span,
    callee_name: &str,
    arg_summary: &str,
    matches: Vec<(Span, String)>,
    repairs: Vec<RepairOption>,
) -> DiagDoc {
    let headline = format!("ambiguous call to `{callee_name}({arg_summary})`");
    let mut doc = DiagDoc::error(E_AMBIGUOUS_CALL, span, headline);
    for (cand_span, sig) in matches {
        doc.labels.push(Label::secondary(
            cand_span,
            format!("candidate `{sig}` matches"),
        ));
    }
    doc.repairs = repairs;
    doc
}

/// Builds a structural type-refusal diagnostic preserving `zed-types`'s plain-English
/// reason and repair hint.
#[must_use]
pub fn refusal_diag(span: Span, refusal: &TypeRefusal) -> DiagDoc {
    DiagDoc::error(E_TYPE_REFUSAL, span, refusal.reason.clone()).with_note(refusal.repair_hint)
}
