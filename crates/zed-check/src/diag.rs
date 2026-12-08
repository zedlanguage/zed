//! Structured `zed-diag::DiagDoc` constructors using canonical `zed-types::TyDoc`
//! formatting and subtype diffs (zero Unicode sentinel protocols).

use zed_diag::{DerivationStep, DiagDoc, Label, RepairOption, Severity};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::{TypeArena, TypeId, TypeRefusal, format_type, format_type_diff};

pub use crate::arrow_names::{
    E_AMBIGUOUS_OVERLOAD, E_DUPLICATE_ARG, E_HALF_NAMED_ARROW, E_PARAM_NAME_OVERLAP_MISMATCH,
    E_POSITIONAL_AFTER_NAMED, E_UNKNOWN_ARG,
};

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
/// Stable diagnostic code: `match` expression does not cover all values of its scrutinee.
pub const E_NON_EXHAUSTIVE_MATCH: &str = "E_NON_EXHAUSTIVE_MATCH";
/// Stable diagnostic code: `match` arm or or-pattern alternative can never match.
pub const E_UNREACHABLE_MATCH_ARM: &str = "E_UNREACHABLE_MATCH_ARM";
/// Stable diagnostic code: alternatives of an `|` or-pattern bind different sets of names.
pub const E_OR_PAT_BINDING_MISMATCH: &str = "E_OR_PAT_BINDING_MISMATCH";
/// Stable diagnostic code: guarded `|` or-pattern with binders has overlapping alternatives.
pub const E_GUARDED_OR_PAT_OVERLAP: &str = "E_GUARDED_OR_PAT_OVERLAP";
/// Stable diagnostic code: `where` guard in a `match` arm is not `bool`.
pub const E_MATCH_GUARD_NOT_BOOL: &str = "E_MATCH_GUARD_NOT_BOOL";
/// Stable diagnostic code: `match` pattern requires a runtime shape/type test not
/// distinguished by its tested fields or atom tags.
pub const E_UNDISCRIMINATED_PAT: &str = "E_UNDISCRIMINATED_PAT";
/// Stable diagnostic code: invalid key type for `Map`, `Set`, or morphism (e.g. NaN float or `Fn`).
pub const E_INVALID_KEY_TYPE: &str = "E_INVALID_KEY_TYPE";
/// Stable diagnostic code: structural `==`, `!=`, `len`, `keys`, or `values` applied to a non-finite collection.
pub const E_NON_FINITE_OP: &str = "E_NON_FINITE_OP";
/// Stable diagnostic code: invalid or refutable pattern in an `else` failure handler.
pub const E_INVALID_ELSE_PAT: &str = "E_INVALID_ELSE_PAT";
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
        active_constraints: Vec::new(),
        target_blocker: None,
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
        active_constraints: Vec::new(),
        target_blocker: None,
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

/// Builds a non-exhaustive `match` diagnostic listing concrete missing-case
/// witness patterns, the remaining uncovered type, and verified surface repairs.
#[must_use]
pub fn non_exhaustive_match_diag(
    arena: &TypeArena,
    interner: &Interner,
    span: Span,
    uncovered_ty: TypeId,
    witnesses: &[String],
    repairs: Vec<RepairOption>,
) -> DiagDoc {
    let uncovered_s = format_type(arena, interner, uncovered_ty);
    let witness_summary = if witnesses.is_empty() {
        format!("`{uncovered_s}`")
    } else {
        witnesses
            .iter()
            .map(|w| format!("`{w}`"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let case_word = if witnesses.len() <= 1 {
        "case"
    } else {
        "cases"
    };
    let headline = format!("non-exhaustive `match`: missing {case_word} {witness_summary}");
    DiagDoc {
        code: E_NON_EXHAUSTIVE_MATCH.into(),
        severity: Severity::Error,
        headline,
        labels: vec![Label::primary(
            span,
            format!("unmatched {case_word}: {witness_summary}"),
        )],
        derivation: vec![DerivationStep::new(
            Some(span),
            format!("uncovered scrutinee residue is `{uncovered_s}`"),
        )],
        notes: vec![format!(
            "add an arm covering {witness_summary} or a trailing `_ -> ...` catch-all"
        )],
        active_constraints: Vec::new(),
        target_blocker: None,
        repairs,
    }
}

/// Builds an unreachable `match` arm (or or-pattern alternative) diagnostic naming
/// earlier covering arms/alternatives and attaching verified delete repairs.
#[must_use]
pub fn unreachable_match_arm_diag(
    span: Span,
    subject: &str,
    covering: &[(Span, String)],
    repairs: Vec<RepairOption>,
) -> DiagDoc {
    let headline = if covering.is_empty() {
        format!("unreachable {subject}: pattern cannot match the scrutinee type")
    } else {
        let names: Vec<&str> = covering.iter().map(|(_, s)| s.as_str()).collect();
        format!(
            "unreachable {subject}: already covered by {}",
            names.join(", ")
        )
    };
    let mut doc = DiagDoc {
        code: E_UNREACHABLE_MATCH_ARM.into(),
        severity: Severity::Error,
        headline,
        labels: vec![Label::primary(
            span,
            format!("this {subject} can never match"),
        )],
        derivation: Vec::new(),
        notes: Vec::new(),
        active_constraints: Vec::new(),
        target_blocker: None,
        repairs,
    };
    for (cov_span, desc) in covering {
        doc.labels.push(Label::secondary(
            *cov_span,
            format!("covered here ({desc})"),
        ));
    }
    doc
}

/// Builds an or-pattern binder-mismatch diagnostic listing missing names and
/// which alternatives bind versus omit them.
#[must_use]
pub fn or_pat_binding_mismatch_diag(
    span: Span,
    name: &str,
    bound_in: &[usize],
    missing_in: &[usize],
) -> DiagDoc {
    let fmt_list = |xs: &[usize]| -> String {
        xs.iter()
            .map(|i| format!("#{}", i + 1))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let headline = format!(
        "or-pattern alternatives must bind the same names: `{name}` is bound in alternative(s) {} but missing in {}",
        fmt_list(bound_in),
        fmt_list(missing_in),
    );
    DiagDoc::error(E_OR_PAT_BINDING_MISMATCH, span, headline)
        .with_note("bind the same variables in every alternative of an `|` pattern, or split into separate arms")
}

/// Builds a guarded or-pattern overlap diagnostic (`L2.7b`) reporting a concrete
/// overlap witness and the split-into-separate-arms repair.
#[must_use]
pub fn guarded_or_pat_overlap_diag(
    span: Span,
    witness: &str,
    repairs: Vec<RepairOption>,
) -> DiagDoc {
    let headline = format!(
        "guarded or-pattern alternatives that bind names must be disjoint: `{witness}` matches multiple alternatives"
    );
    DiagDoc {
        code: E_GUARDED_OR_PAT_OVERLAP.into(),
        severity: Severity::Error,
        headline,
        labels: vec![Label::primary(
            span,
            format!("value `{witness}` matches more than one alternative under this guard"),
        )],
        derivation: vec![DerivationStep::new(
            Some(span),
            format!("concrete overlap witness: `{witness}`"),
        )],
        notes: vec![
            "split the alternatives into separate guarded arms so binding order is unambiguous"
                .to_owned(),
        ],
        active_constraints: Vec::new(),
        target_blocker: None,
        repairs,
    }
}

/// Builds a `where`-guard non-`bool` diagnostic.
#[must_use]
pub fn match_guard_not_bool_diag(
    arena: &TypeArena,
    interner: &Interner,
    span: Span,
    found: TypeId,
) -> DiagDoc {
    let found_s = format_type(arena, interner, found);
    DiagDoc::error(
        E_MATCH_GUARD_NOT_BOOL,
        span,
        format!("`match` guard must have type `bool`, found `{found_s}`"),
    )
}

/// Builds an undiscriminated pattern diagnostic when a record, struct, tuple,
/// or range pattern claims coverage/narrowing that runtime tests cannot
/// distinguish from `rem_ty`.
#[must_use]
pub fn undiscriminated_pat_diag(
    arena: &TypeArena,
    interner: &Interner,
    span: Span,
    reason: &str,
    rem_ty: TypeId,
) -> DiagDoc {
    let rem_s = format_type(arena, interner, rem_ty);
    DiagDoc::error(
        E_UNDISCRIMINATED_PAT,
        span,
        format!("pattern cannot be distinguished from remaining scrutinee `{rem_s}`: {reason}"),
    )
    .with_note(
        "discriminate union variants with a shared tag field (e.g., `tag: #variant`) or tagged atoms",
    )
}

/// Builds an invalid-key-type diagnostic for `Map`, `Set`, or morphism domains
/// (e.g., float types that include `NaN` or opaque function types).
#[must_use]
pub fn invalid_key_type_diag(
    arena: &TypeArena,
    interner: &Interner,
    span: Span,
    key_ty: TypeId,
    reason: &str,
) -> DiagDoc {
    let key_s = format_type(arena, interner, key_ty);
    DiagDoc::error(
        E_INVALID_KEY_TYPE,
        span,
        format!("invalid collection key type `{key_s}`: {reason}"),
    )
    .with_note("exclude `NaN` (e.g. `f64[0.0..=1.0]` or `f64 \\ NaN`) or use a comparable key type")
}

/// Builds a non-finite collection operation diagnostic (`==`, `!=`, `len`,
/// `count`, `keys`, `values` on open ranges, non-finite morphisms, or functions).
#[must_use]
pub fn non_finite_op_diag(
    arena: &TypeArena,
    interner: &Interner,
    span: Span,
    op_name: &str,
    ty: TypeId,
) -> DiagDoc {
    let ty_s = format_type(arena, interner, ty);
    DiagDoc::error(
        E_NON_FINITE_OP,
        span,
        format!("operation `{op_name}` requires a finite collection, found `{ty_s}`"),
    )
    .with_note("bound the collection domain (e.g. a finite range `a..=b`, `Map`, `Set`, or `[T]`)")
}
