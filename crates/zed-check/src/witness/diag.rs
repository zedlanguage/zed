//! Structured 4-part collision and refusal diagnostics with verified closed
//! repair menus for remap injectivity witnesses (`R3-02a`).

use zed_diag::{DerivationStep, DiagDoc, Label, RepairOption, RepairSafety, Severity};
use zed_domains::{CatalogEntry, CollisionCounterexample, InjectivityRefusal, WitnessVal};
use zed_intern::{Interner, SymId};
use zed_span::Span;

/// Stable diagnostic code: concrete key collision proved on a remap key map.
pub const E_REMAP_COLLISION: &str = "E_REMAP_COLLISION";

/// Stable diagnostic code: remap key map could not be proved injective within
/// the fixed 9-entry catalog (deterministic structural refusal).
pub const E_REMAP_UNPROVED_INJECTIVE: &str = "E_REMAP_UNPROVED_INJECTIVE";

/// Returns the plain-English surface name for a [`CatalogEntry`].
#[must_use]
pub const fn catalog_entry_name(entry: CatalogEntry) -> &'static str {
    match entry {
        CatalogEntry::Identity => "identity or tagged injection",
        CatalogEntry::TuplePermute => "tuple permutation or re-association",
        CatalogEntry::ComponentProduct => "componentwise injective product",
        CatalogEntry::WideningResidue => "widening with source-key residue",
        CatalogEntry::StrictMonotone => "strictly monotone arithmetic or piecewise map",
        CatalogEntry::ContiguousMod => "contiguous modulo over a bounded window",
        CatalogEntry::EuclideanPackUnpack => "Euclidean affine packing or unpacking",
        CatalogEntry::FullColumnRankAffine => "full-column-rank integer affine map",
        CatalogEntry::VerifiedFacet => "verified `@injective` function or `unique` field",
        CatalogEntry::BitSwizzleAffine => {
            "GF(2)-linear bit-swizzle or two-level affine+XOR bijection"
        }
    }
}

/// Formats a [`WitnessVal`] in canonical surface Zed syntax.
#[must_use]
pub fn format_witness_val(val: &WitnessVal, interner: &Interner) -> String {
    match val {
        WitnessVal::Int(n) => n.to_string(),
        WitnessVal::Rat(r) => r.to_string(),
        WitnessVal::OpaqueIdx(idx) => format!("k{idx}"),
        WitnessVal::Tag { tag_id, payload } => {
            let tag = SymId(*tag_id);
            let name = interner.resolve(tag).unwrap_or("tag");
            if matches!(payload.as_ref(), WitnessVal::Tuple(v) if v.is_empty()) {
                format!("#{name}")
            } else {
                format!("#{name}({})", format_witness_val(payload, interner))
            }
        }
        WitnessVal::Tuple(elems) => {
            let parts: Vec<String> = elems
                .iter()
                .map(|e| format_witness_val(e, interner))
                .collect();
            format!("({})", parts.join(", "))
        }
        WitnessVal::OpaqueVal => "<opaque>".to_string(),
    }
}

/// Builds a 4-part collision [`DiagDoc`] with concrete witness pair, causal
/// derivation, and the closed repair menu (defaulting to key parameter `k`).
#[must_use]
pub fn build_collision_diag(
    span: Span,
    col: &CollisionCounterexample,
    interner: &Interner,
    source: Option<&str>,
) -> DiagDoc {
    build_collision_diag_for_key(span, col, interner, source, Some("k"))
}

pub(crate) fn build_collision_diag_for_key(
    span: Span,
    col: &CollisionCounterexample,
    interner: &Interner,
    source: Option<&str>,
    key_label: Option<&str>,
) -> DiagDoc {
    let k1 = format_witness_val(&col.first_key, interner);
    let k2 = format_witness_val(&col.second_key, interner);
    let out = format_witness_val(&col.shared_output, interner);
    let entry_label = catalog_entry_name(col.nearest_entry);
    let headline =
        format!("remap key collision: distinct keys `{k1}` and `{k2}` both map to `{out}`.");

    let mut doc = DiagDoc {
        code: E_REMAP_COLLISION.into(),
        severity: Severity::Error,
        headline,
        labels: vec![Label::primary(
            span,
            format!("keys `{k1}` and `{k2}` collide on `{out}`"),
        )],
        derivation: vec![
            DerivationStep::new(
                Some(span),
                format!("both `{k1}` and `{k2}` belong to the source key domain"),
            ),
            DerivationStep::new(Some(span), col.reason.clone()),
            DerivationStep::new(
                None,
                format!(
                    "nearest injectivity rule #{}: {entry_label}",
                    col.nearest_entry.number()
                ),
            ),
        ],
        notes: vec![
            "distinct source keypaths may not merge silently under the remap conservation law"
                .to_string(),
            "repairs: (1) widen via `.group(...)` to retain source keys, (2) aggregate colliding \
                entries via `><` or `with reducer(op)`, or (3) use an injective key map"
                .to_string(),
        ],
        active_constraints: Vec::new(),
        target_blocker: None,
        repairs: closed_repair_menu(span, source, key_label),
    };
    if doc.repairs.is_empty() {
        doc.notes
            .push("pass a source slice to synthesize span-attached repair edits".to_string());
    }
    doc
}

/// Builds a 4-part deterministic refusal [`DiagDoc`] (explicitly stating that
/// injectivity was not decided rather than claiming a false collision).
#[must_use]
pub fn build_refusal_diag(
    span: Span,
    refusal: &InjectivityRefusal,
    source: Option<&str>,
) -> DiagDoc {
    build_refusal_diag_for_key(span, refusal, source, Some("k"))
}

pub(crate) fn build_refusal_diag_for_key(
    span: Span,
    refusal: &InjectivityRefusal,
    source: Option<&str>,
    key_label: Option<&str>,
) -> DiagDoc {
    let entry_label = catalog_entry_name(refusal.nearest_entry);
    let headline = format!(
        "the checker could not prove this key map is injective under {entry_label}, so it is not \
            proved collision-free."
    );
    let mut derivation = vec![
        DerivationStep::new(Some(span), format!("because {}", refusal.reason)),
        DerivationStep::new(
            None,
            format!(
                "nearest catalog entry #{}: {entry_label}",
                refusal.nearest_entry.number()
            ),
        ),
    ];
    if let Some(dr) = &refusal.domain_refusal {
        derivation.push(DerivationStep::new(
            None,
            format!("domain solver structural refusal: {}", dr.reason),
        ));
    }

    DiagDoc {
        code: E_REMAP_UNPROVED_INJECTIVE.into(),
        severity: Severity::Error,
        headline,
        labels: vec![Label::primary(
            span,
            "injectivity could not be established by the fixed 9-entry catalog",
        )],
        derivation,
        notes: vec![
            format!("hint: {}", refusal.repair_hint),
            "repairs: (1) widen via `.group(...)`, (2) aggregate via `><` or `with reducer(op)`, or \
                (3) attach a proof-grade `@injective` witness".to_string(),
        ],
        active_constraints: Vec::new(),
        target_blocker: None,
        repairs: closed_repair_menu(span, source, key_label),
    }
}

fn closed_repair_menu(
    span: Span,
    source: Option<&str>,
    key_label: Option<&str>,
) -> Vec<RepairOption> {
    let (Some(src), Some(key_name)) = (source, key_label) else {
        return Vec::new();
    };
    if span.is_synthetic() {
        return Vec::new();
    }
    let start = span.start.as_usize();
    let end = span.end.as_usize();
    let Some(expr_text) = src.get(start..end) else {
        return Vec::new();
    };
    if expr_text.is_empty() {
        return Vec::new();
    }
    vec![
        RepairOption::single(
            span,
            format!("({expr_text}, {key_name})"),
            format!(
                "widen output key to retain source key `{key_name}` as an inner residue (or use \
                    `.group(...)`)"
            ),
        )
        .with_safety(RepairSafety::LocalControlOrFallback),
        RepairOption::single(
            span,
            format!("({expr_text}) >< (+)"),
            "explicitly aggregate colliding entries with a verified reducer `><`",
        )
        .with_safety(RepairSafety::LocalControlOrFallback),
    ]
}
