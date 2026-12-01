//! Crisp structured 4-part [`DiagDoc`] diagnostics for relational joins, `diff`,
//! and range-algebra join domain checks (`R3-02b2/join-3reg`).

use zed_diag::{DerivationStep, DiagDoc, Label, Severity};
use zed_intern::Interner;
use zed_span::Span;
use zed_types::{KeyValidity, TypeArena, TypeId, format_type};

use crate::join::policy::JoinRegion;

/// Join operand is not a collection, morphism, array, set, or range type.
pub const E_JOIN_NON_COLLECTION: &str = "E_JOIN_NON_COLLECTION";
/// Join key domain contains an unorderable carrier (`NaN`-bearing float or function).
pub const E_JOIN_INVALID_KEY: &str = "E_JOIN_INVALID_KEY";
/// Join operands have incompatible (disjoint-carrier) key types.
pub const E_JOIN_INCOMPATIBLE_KEYS: &str = "E_JOIN_INCOMPATIBLE_KEYS";
/// A `#assertEmpty` region is statically guaranteed non-empty (always fails).
pub const E_JOIN_ASSERT_EMPTY_VIOLATED: &str = "E_JOIN_ASSERT_EMPTY_VIOLATED";
/// N-way join requires at least two input relations.
pub const E_JOIN_NWAY_TOO_FEW: &str = "E_JOIN_NWAY_TOO_FEW";
/// Range-algebra overlap join operand has an invalid or unordered endpoint key type.
pub const E_JOIN_INVALID_INTERVAL: &str = "E_JOIN_INVALID_INTERVAL";

/// Builds a diagnostic when a join operand is not a collection or morphism.
#[must_use]
pub fn diag_non_collection(
    arena: &TypeArena,
    interner: &Interner,
    op_name: &str,
    ty: TypeId,
    span: Span,
) -> DiagDoc {
    let ty_s = format_type(arena, interner, ty);
    let mut doc = DiagDoc::new(
        Severity::Error,
        E_JOIN_NON_COLLECTION,
        span,
        format!("`{op_name}` requires a collection, map, array, set, or range; found `{ty_s}`"),
    );
    doc.labels.push(Label::primary(
        span,
        format!("type `{ty_s}` is not joinable"),
    ));
    doc.notes.push(
        "joins operate on morphisms (`L .. U -> V`), maps (`Map(K, V)`), arrays (`[T]`), sets (`Set(T)`), and ranges (`Range(T)`)."
            .to_owned(),
    );
    doc
}

/// Builds a diagnostic when a join key type fails [`zed_types::is_valid_key_type`].
#[must_use]
pub fn diag_invalid_key(
    arena: &TypeArena,
    interner: &Interner,
    op_name: &str,
    key_ty: TypeId,
    validity: KeyValidity,
    span: Span,
) -> DiagDoc {
    let key_s = format_type(arena, interner, key_ty);
    let reason = match validity {
        KeyValidity::MayContainNan(kind) => {
            format!(
                "key domain `{key_s}` may contain `{kind:?}` NaN, which lacks canonical equality"
            )
        }
        KeyValidity::ContainsFunction | KeyValidity::Valid => {
            format!(
                "key domain `{key_s}` contains a first-class function or open universal carrier"
            )
        }
    };
    let mut doc = DiagDoc::new(
        Severity::Error,
        E_JOIN_INVALID_KEY,
        span,
        format!("invalid join key type in `{op_name}`: {reason}"),
    );
    doc.labels
        .push(Label::primary(span, format!("invalid key type `{key_s}`")));
    doc.notes.push(
        "narrow floating-point keys to exclude `NaN` (`f64 & !NaN`) or project an orderable key via `.rekey(...)`."
            .to_owned(),
    );
    doc
}

/// Builds a diagnostic when two join operands have disjoint key carriers.
#[must_use]
pub fn diag_incompatible_keys(
    arena: &TypeArena,
    interner: &Interner,
    op_name: &str,
    left: (TypeId, Span),
    right: (TypeId, Span),
    call_span: Span,
) -> DiagDoc {
    let (left_key, left_span) = left;
    let (right_key, right_span) = right;
    let ls = format_type(arena, interner, left_key);
    let rs = format_type(arena, interner, right_key);
    let mut doc = DiagDoc::new(
        Severity::Error,
        E_JOIN_INCOMPATIBLE_KEYS,
        call_span,
        format!(
            "incompatible join key types in `{op_name}`: `{ls}` vs `{rs}` share no value carrier"
        ),
    );
    doc.labels.push(Label::primary(
        call_span,
        "join key types have disjoint carriers",
    ));
    doc.labels.push(Label::secondary(
        left_span,
        format!("left key domain `{ls}`"),
    ));
    doc.labels.push(Label::secondary(
        right_span,
        format!("right key domain `{rs}`"),
    ));
    doc.derivation.push(DerivationStep::new(
        Some(left_span),
        format!("left operand permits keys in `{ls}`"),
    ));
    doc.derivation.push(DerivationStep::new(
        Some(right_span),
        format!("right operand permits keys in `{rs}`"),
    ));
    doc.notes.push(
        "rekey one side into a common key type with `.rekey(...)` before joining.".to_owned(),
    );
    doc
}

/// Builds a diagnostic when a `#assertEmpty` region is statically guaranteed non-empty.
#[must_use]
pub fn diag_assert_empty_violated(
    arena: &TypeArena,
    interner: &Interner,
    op_name: &str,
    region: JoinRegion,
    witness_domain: TypeId,
    call_span: Span,
) -> DiagDoc {
    let dom_s = format_type(arena, interner, witness_domain);
    let region_label = region.label();
    let mut doc = DiagDoc::new(
        Severity::Error,
        E_JOIN_ASSERT_EMPTY_VIOLATED,
        call_span,
        format!(
            "`{op_name}` `#assertEmpty` on {region_label} is statically violated: keys in `{dom_s}` are guaranteed present"
        ),
    );
    doc.labels.push(Label::primary(
        call_span,
        format!("region {region_label} is guaranteed to contain `{dom_s}`"),
    ));
    doc.derivation.push(DerivationStep::new(
        Some(call_span),
        format!("unified 3-region join law derives non-empty guaranteed witness `{dom_s}`"),
    ));
    doc.notes.push(
        "relax `#assertEmpty` to `#keep` or `#drop`, or narrow the input key domains so the forbidden region is empty."
            .to_owned(),
    );
    doc
}

/// Builds a diagnostic when `check_nway_join` receives fewer than 2 inputs.
#[must_use]
pub fn diag_nway_too_few(count: usize, span: Span) -> DiagDoc {
    let mut doc = DiagDoc::new(
        Severity::Error,
        E_JOIN_NWAY_TOO_FEW,
        span,
        format!("n-way join requires at least 2 input relations; received {count}"),
    );
    doc.labels
        .push(Label::primary(span, "expected at least two join inputs"));
    doc
}

/// Builds a diagnostic when a range-algebra overlap join operand has invalid endpoints.
#[must_use]
pub fn diag_invalid_interval(
    arena: &TypeArena,
    interner: &Interner,
    lo_ty: TypeId,
    hi_ty: TypeId,
    span: Span,
) -> DiagDoc {
    let ls = format_type(arena, interner, lo_ty);
    let hs = format_type(arena, interner, hi_ty);
    let mut doc = DiagDoc::new(
        Severity::Error,
        E_JOIN_INVALID_INTERVAL,
        span,
        format!(
            "interval overlap join requires compatible ordered endpoint types; found `[{ls} .. {hs}]`"
        ),
    );
    doc.labels.push(Label::primary(
        span,
        "incompatible or unorderable interval bounds",
    ));
    doc
}
