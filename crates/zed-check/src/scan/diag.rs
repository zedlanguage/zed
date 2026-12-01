//! Structured 4-part prefix-scan refusal diagnostics with concrete surface
//! repair options (`E_SCAN_NON_ASSOCIATIVE`, `E_SCAN_MISSING_IDENTITY`,
//! `E_SCAN_UNLIFTED_ATOMS`, `R3-02b2`).

use zed_diag::{DerivationStep, DiagDoc, Label, RepairOption, RepairSafety, Severity};
use zed_span::Span;

use crate::scan::synth::ScanRefusalReason;

/// Stable diagnostic code: caller requested `#parallel` (or `#canonicalTree` on
/// an opaque recurrence) but the scan step is not statically proven associative.
pub const E_SCAN_NON_ASSOCIATIVE: &str = "E_SCAN_NON_ASSOCIATIVE";

/// Stable diagnostic code: 1-argument `scan(op)` invoked with an operator or
/// combiner that has no finite canonical identity element.
pub const E_SCAN_MISSING_IDENTITY: &str = "E_SCAN_MISSING_IDENTITY";

/// Stable diagnostic code: caller requested `#parallel` on a scan whose receiver,
/// seed, or step callback surfaces failure atoms (violating the Unlifted-Carrier Rule).
pub const E_SCAN_UNLIFTED_ATOMS: &str = "E_SCAN_UNLIFTED_ATOMS";

/// Builds a structured diagnostic when an explicit `#parallel` or
/// `#canonicalTree` strategy cannot be discharged for a scan recurrence.
#[must_use]
pub(crate) fn non_associative_strategy_diag(
    call_span: Span,
    strategy_span: Span,
    refusal: ScanRefusalReason,
    rationale: &str,
    allow_canonical_tree: bool,
) -> DiagDoc {
    let headline = format!(
        "prefix scan cannot discharge requested parallel strategy: {}",
        refusal.summary(),
    );
    let mut repairs = Vec::new();
    if allow_canonical_tree {
        repairs.push(
            RepairOption::single(
                strategy_span,
                "#canonicalTree",
                "use deterministic `#canonicalTree` balanced binary-tree scan",
            )
            .with_safety(RepairSafety::LocalControlOrFallback),
        );
    }
    repairs.push(
        RepairOption::single(
            strategy_span,
            "#sequential",
            "switch to strict left-to-right `#sequential` scan",
        )
        .with_safety(RepairSafety::LocalControlOrFallback),
    );
    DiagDoc {
        code: E_SCAN_NON_ASSOCIATIVE.into(),
        severity: Severity::Error,
        headline,
        labels: vec![
            Label::primary(
                strategy_span,
                "strategy cannot be proven bit-for-bit associative",
            ),
            Label::secondary(call_span, "scan recurrence analyzed here"),
        ],
        derivation: vec![
            DerivationStep::new(
                Some(call_span),
                "synthesizing associative combiner for prefix scan step",
            ),
            DerivationStep::new(Some(strategy_span), rationale.to_owned()),
        ],
        notes: vec![
            "Blelloch parallel scans require an exact bit-for-bit associative combiner (direct monoid, exact semiring-affine, coupled linear matrix, or finite-state transition table).".into(),
        ],
        active_constraints: Vec::new(),
        target_blocker: None,
        repairs,
    }
}

/// Builds a structured diagnostic when 1-argument `xs.scan(step)` has no finite
/// canonical identity element (for example `min`/`max` over unbounded `int`).
#[must_use]
pub(crate) fn missing_identity_diag(call_span: Span, step_span: Span, op_desc: &str) -> DiagDoc {
    DiagDoc {
        code: E_SCAN_MISSING_IDENTITY.into(),
        severity: Severity::Error,
        headline: format!(
            "1-argument `scan` requires a monoid with a finite identity element, but `{op_desc}` has none"
        ),
        labels: vec![
            Label::primary(
                step_span,
                "no finite identity element for this step combiner",
            ),
            Label::secondary(call_span, "supply an explicit initial accumulator seed"),
        ],
        derivation: vec![
            DerivationStep::new(
                Some(call_span),
                "checking 1-argument scan for canonical monoid identity",
            ),
            DerivationStep::new(
                Some(step_span),
                format!("combiner `{op_desc}` has no finite state-carrier identity element"),
            ),
        ],
        notes: vec![
            "Use the 2-argument form `xs.scan(init, step)` to provide an explicit initial seed."
                .into(),
        ],
        active_constraints: Vec::new(),
        target_blocker: None,
        repairs: vec![
            RepairOption::single(
                Span::new(step_span.file, step_span.start, step_span.start),
                "init, ",
                "pass an explicit initial accumulator value before the step function",
            )
            .with_safety(RepairSafety::LocalControlOrFallback),
        ],
    }
}

/// Builds a structured diagnostic when `#parallel` is requested on a scan whose
/// input elements, seed, or step callback may produce failure atoms.
#[must_use]
pub(crate) fn unlifted_atoms_diag(call_span: Span, strategy_span: Span, origin: &str) -> DiagDoc {
    DiagDoc {
        code: E_SCAN_UNLIFTED_ATOMS.into(),
        severity: Severity::Error,
        headline: format!(
            "prefix scan with `#parallel` violates the Unlifted-Carrier Rule: {origin}"
        ),
        labels: vec![
            Label::primary(
                strategy_span,
                "`#parallel` forbidden when failure atoms may occur",
            ),
            Label::secondary(
                call_span,
                "handle failure atoms before scanning or use `#sequential`",
            ),
        ],
        derivation: vec![
            DerivationStep::new(
                Some(call_span),
                "enforcing Unlifted-Carrier Rule for parallel prefix scan",
            ),
            DerivationStep::new(Some(strategy_span), origin.to_owned()),
        ],
        notes: vec![
            "Parallel Blelloch lowering requires a pure atom-free carrier. Handle failure atoms with `else` first or pass `#sequential`.".into(),
        ],
        active_constraints: Vec::new(),
        target_blocker: None,
        repairs: vec![
            RepairOption::single(
                strategy_span,
                "#sequential",
                "switch to `#sequential` to preserve left-to-right failure ordering",
            )
            .with_safety(RepairSafety::LocalControlOrFallback),
        ],
    }
}
