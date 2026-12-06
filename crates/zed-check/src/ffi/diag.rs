//! Structured fail-closed [`FfiViolation`] diagnostics and verified
//! [`RepairOption`] synthesis for [`super`].

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_span::Span;

use super::{
    E_FFI_ALIGNMENT_MISMATCH, E_FFI_INVALID_ATTR, E_FFI_MISSING_LOST_ATOM,
    E_FFI_MUST_CONSUME_HANDLE, E_FFI_SECRET_LEAK, E_FFI_SIZE_OVERFLOW, E_FFI_UNREPRESENTABLE_TYPE,
};

/// Structured fail-closed FFI violation emitted by [`super`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FfiViolation {
    /// A Zed type has no sound C ABI representation at this boundary.
    UnrepresentableType {
        /// Span of offending parameter, field, or return type.
        span: Span,
        /// Context label (e.g. `"parameter `x` of `foo`"`).
        context: String,
        /// Concrete reason why the type cannot cross C ABI.
        reason: String,
        /// Suggested surface replacement type/annotation text, if available.
        repair_snippet: Option<String>,
        /// Human-readable repair summary.
        repair_label: Option<String>,
    },
    /// `@foreign` signature touching handles, callbacks, or isolated libs omitted `#lost`.
    MissingLostAtom {
        /// Return-type span.
        span: Span,
        /// Function name.
        fn_name: String,
        /// Reason `#lost` is mandatory on all targets.
        reason: String,
    },
    /// Invalid `@align`/`@packed`, overlapping/misaligned `at(N)`, or `held(aligned:)` mismatch.
    AlignmentMismatch {
        /// Offending span.
        span: Span,
        /// Detailed explanation.
        detail: String,
    },
    /// Checked `u64` byte-size or field-offset overflow.
    SizeOverflow {
        /// Offending span.
        span: Span,
        /// Detailed explanation.
        detail: String,
    },
    /// Linear `mustConsume` handle or fallible C finalizer contract violation.
    MustConsumeHandle {
        /// Offending span.
        span: Span,
        /// Optional declaration span for secondary label.
        decl_span: Option<Span>,
        /// Detailed explanation.
        detail: String,
        /// Optional author `else:` remediation guidance.
        remediation: Option<String>,
        /// Suggested consumer repair snippets.
        repair_consumers: Vec<String>,
    },
    /// `#secret` / `@cryptosafe` value or scope crossing an unverified foreign boundary.
    SecretLeak {
        /// Offending span.
        span: Span,
        /// Detailed explanation.
        detail: String,
        /// Optional repair snippet (e.g. `@declassify`).
        repair_snippet: Option<String>,
    },
    /// Malformed `@foreign`/`@export` attribute, opaque-by-value, or layout-hint wire error.
    InvalidAttr {
        /// Offending span.
        span: Span,
        /// Detailed explanation.
        detail: String,
    },
}

impl FfiViolation {
    /// Returns the permanent `E_FFI_*` diagnostic code for this violation.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::UnrepresentableType { .. } => E_FFI_UNREPRESENTABLE_TYPE,
            Self::MissingLostAtom { .. } => E_FFI_MISSING_LOST_ATOM,
            Self::AlignmentMismatch { .. } => E_FFI_ALIGNMENT_MISMATCH,
            Self::SizeOverflow { .. } => E_FFI_SIZE_OVERFLOW,
            Self::MustConsumeHandle { .. } => E_FFI_MUST_CONSUME_HANDLE,
            Self::SecretLeak { .. } => E_FFI_SECRET_LEAK,
            Self::InvalidAttr { .. } => E_FFI_INVALID_ATTR,
        }
    }

    /// Renders this violation as a structured [`DiagDoc`] with verified [`RepairOption`]s.
    #[must_use]
    pub fn to_diag(&self) -> DiagDoc {
        match self {
            Self::UnrepresentableType {
                span,
                context,
                reason,
                repair_snippet,
                repair_label,
            } => diag_unrepresentable(
                *span,
                context,
                reason,
                repair_snippet.as_deref(),
                repair_label.as_deref(),
            ),
            Self::MissingLostAtom {
                span,
                fn_name,
                reason,
            } => diag_missing_lost(*span, fn_name, reason),
            Self::AlignmentMismatch { span, detail } => {
                DiagDoc::error(E_FFI_ALIGNMENT_MISMATCH, *span, detail.clone()).with_note(
                    "alignments and pack values must be positive powers of two and non-overlapping",
                )
            }
            Self::SizeOverflow { span, detail } => {
                DiagDoc::error(E_FFI_SIZE_OVERFLOW, *span, detail.clone())
                    .with_note("all C ABI sizes and offsets must fit without overflow in `u64`")
            }
            Self::MustConsumeHandle {
                span,
                decl_span,
                detail,
                remediation,
                repair_consumers,
            } => diag_must_consume(
                *span,
                *decl_span,
                detail,
                remediation.as_deref(),
                repair_consumers,
            ),
            Self::SecretLeak {
                span,
                detail,
                repair_snippet,
            } => diag_secret_leak(*span, detail, repair_snippet.as_deref()),
            Self::InvalidAttr { span, detail } => {
                DiagDoc::error(E_FFI_INVALID_ATTR, *span, detail.clone())
            }
        }
    }
}

fn diag_unrepresentable(
    span: Span,
    context: &str,
    reason: &str,
    repair_snippet: Option<&str>,
    repair_label: Option<&str>,
) -> DiagDoc {
    let mut doc = DiagDoc::error(
        E_FFI_UNREPRESENTABLE_TYPE,
        span,
        format!("non-C-ABI type in {context}: {reason}"),
    )
    .with_note(
        "C FFI requires fixed-width scalars, closed structs/unions, fixed arrays, opaque handles behind `Ptr(T)`, or `--c-library` arena types",
    );
    if let Some(snippet) = repair_snippet {
        let label = match repair_label {
            Some(l) => l.to_owned(),
            None => format!("replace with `{snippet}`"),
        };
        doc = doc.with_repair(
            RepairOption::single(span, snippet.to_owned(), label)
                .with_safety(RepairSafety::ApiChanging),
        );
    }
    doc
}

fn diag_missing_lost(span: Span, fn_name: &str, reason: &str) -> DiagDoc {
    let insert_end = Span::new(span.file, span.end, span.end);
    DiagDoc::error(
        E_FFI_MISSING_LOST_ATOM,
        span,
        format!("`@foreign` signature `{fn_name}` must include `#lost` in its return type: {reason}"),
    )
    .with_note(
        "`design/05-06 §1.1(3)`: `#lost` is mandatory on every target for portable FFI failure handling",
    )
    .with_repair(
        RepairOption::single(
            insert_end,
            " | #lost",
            "add `| #lost` to the `@foreign` return union",
        )
        .with_safety(RepairSafety::ApiChanging),
    )
}

fn diag_must_consume(
    span: Span,
    decl_span: Option<Span>,
    detail: &str,
    remediation: Option<&str>,
    repair_consumers: &[String],
) -> DiagDoc {
    let mut doc = DiagDoc::error(E_FFI_MUST_CONSUME_HANDLE, span, detail.to_owned());
    if let Some(dsp) = decl_span {
        doc = doc.with_secondary_label(dsp, "linear FFI handle declared here");
    }
    if let Some(msg) = remediation {
        doc = doc.with_note(msg.to_owned());
    }
    let insert_end = Span::new(span.file, span.end, span.end);
    for consumer in repair_consumers {
        doc = doc.with_repair(
            RepairOption::single(
                insert_end,
                format!("; {consumer}(handle)"),
                format!("consume handle with `{consumer}`"),
            )
            .with_safety(RepairSafety::LocalControlOrFallback),
        );
    }
    doc
}

fn diag_secret_leak(span: Span, detail: &str, repair_snippet: Option<&str>) -> DiagDoc {
    let mut doc = DiagDoc::error(E_FFI_SECRET_LEAK, span, detail.to_owned()).with_note(
        "`@cryptosafe` `#secret` data cannot leave Zed's constant-time boundary into foreign C code without explicit `@declassify`",
    );
    if let Some(snippet) = repair_snippet {
        doc = doc.with_repair(
            RepairOption::single(
                span,
                snippet.to_owned(),
                "explicitly declassify verified public output before crossing FFI",
            )
            .with_safety(RepairSafety::ApiChanging),
        );
    }
    doc
}
