//! Structured diagnostics, causal provenance derivation chains, and verified
//! repair menus for precision-contamination leaks and unconditional inexactness
//! warnings (`design/04-05 §3.2`).

#![forbid(unsafe_code)]

use zed_diag::{DerivationStep, DiagDoc, RepairOption, RepairSafety};
use zed_hash::FastHashSet;
use zed_span::Span;

use super::{
    E_PRECISION_INVALID_APPROX, E_PRECISION_LEAK, E_PRECISION_NON_REMOVABLE, OriginArena, OriginId,
    OriginNode, PrecisionLevel, PrecisionOriginKind, W_INEXACT_EQ, W_INEXACT_MAP_KEY,
    W_INEXACT_ROUNDED_EQ,
};

/// Builds a compile-error [`DiagDoc`] (`E_PRECISION_LEAK`) tracing every rounding,
/// `@approx`, or quantization origin site along the data-flow chain (`§3.2`).
#[must_use]
pub fn diag_precision_leak(
    span: Span,
    target_desc: &str,
    actual: &PrecisionLevel,
    required: &PrecisionLevel,
    origins: &OriginArena,
    origin_id: Option<OriginId>,
) -> DiagDoc {
    let mut doc = DiagDoc::error(
        E_PRECISION_LEAK,
        span,
        format!(
            "precision leak into {target_desc}: value has precision `{actual}`, but boundary requires `<= {required}`"
        ),
    )
    .with_note("precision facts follow `#exact < #ieee < #approx(...) < #quantized` and cannot be silently downgraded")
    .with_repair(
        RepairOption::single(
            span,
            format!("with precision({actual})"),
            format!("relax boundary precision requirement to `{actual}`"),
        )
        .with_safety(RepairSafety::PrecisionOrOrderRelaxing),
    )
    .with_repair(
        RepairOption::single(span, "rat(x)", "compute with exact `rat` or `int` carrier")
            .with_safety(RepairSafety::ApiChanging),
    );
    for step in collect_derivation_steps(origins, origin_id) {
        doc = doc.with_derivation_step(step.span, step.message);
    }
    doc
}

/// Builds a compile-error [`DiagDoc`] (`E_PRECISION_NON_REMOVABLE`) rejecting
/// `without inexact(...)` or `without precision(...)` (`§3.1.3`, `design/04-04 §2.3.5`).
#[must_use]
pub fn diag_precision_non_removable(span: Span, facet_name: &str) -> DiagDoc {
    DiagDoc::error(
        E_PRECISION_NON_REMOVABLE,
        span,
        format!("`without {facet_name}(...)` is forbidden: `{facet_name}` is a non-removable flow facet"),
    )
    .with_note("only `units`, `names`, and `order` set `removable: true`; compute in `int` or `rat` to stay `#exact`")
}

/// Builds a compile-error [`DiagDoc`] (`E_PRECISION_INVALID_APPROX`) rejecting malformed,
/// non-constant, negative, or unknown `#approx(...)` / `@approx(...)` error bounds.
#[must_use]
pub fn diag_precision_invalid_approx(span: Span, detail: &str) -> DiagDoc {
    DiagDoc::error(
        E_PRECISION_INVALID_APPROX,
        span,
        format!("invalid approximate precision bounds: {detail}"),
    )
    .with_note("`#approx(relErr:, absErr:)` requires non-negative compile-time constant rational/float bounds")
}

/// Builds an unconditional warning [`DiagDoc`] (`W_INEXACT_EQ` or `W_INEXACT_ROUNDED_EQ`)
/// for `==` / `!=` involving any value carrying `inexact()` / `#ieee` / `#approx` / `#quantized`.
#[must_use]
pub fn diag_inexact_eq_warning(
    span: Span,
    op_str: &str,
    joined_level: &PrecisionLevel,
    rounded_from_inexact: bool,
    origins: &OriginArena,
    origin_id: Option<OriginId>,
) -> DiagDoc {
    let mut doc = if rounded_from_inexact {
        DiagDoc::warning(
            W_INEXACT_ROUNDED_EQ,
            span,
            format!(
                "exact `{op_str}` on rounded `{joined_level}` expression: upstream rounding can cross a halfway tie"
            ),
        )
        .with_note("compare with a pre-rounding tolerance check instead of exact equality after `round`/`floor`/`ceil`/`trunc`")
        .with_repair(
            RepairOption::single(
                span,
                "abs(expr - target) <= tol",
                "replace with pre-rounding tolerance check",
            )
            .with_safety(RepairSafety::PrecisionOrOrderRelaxing),
        )
    } else {
        DiagDoc::warning(
            W_INEXACT_EQ,
            span,
            format!("exact `{op_str}` comparison on `{joined_level}` value"),
        )
        .with_note("floating-point, approximate, or quantized rounding can break exact equality")
        .with_repair(
            RepairOption::single(
                span,
                "abs(a - b) <= tol",
                "replace exact equality with tolerance check `abs(a - b) <= tol`",
            )
            .with_safety(RepairSafety::PrecisionOrOrderRelaxing),
        )
        .with_repair(
            RepairOption::single(span, "rat", "use exact `int` or `rat` carrier")
                .with_safety(RepairSafety::ApiChanging),
        )
    };
    for step in collect_derivation_steps(origins, origin_id) {
        doc = doc.with_derivation_step(step.span, step.message);
    }
    doc
}

/// Builds an unconditional warning [`DiagDoc`] (`W_INEXACT_MAP_KEY`) for using an
/// inexact/`#approx`/`#quantized` float as a map/set key (`§3.2`).
#[must_use]
pub fn diag_inexact_map_key_warning(
    span: Span,
    key_level: &PrecisionLevel,
    origins: &OriginArena,
    origin_id: Option<OriginId>,
) -> DiagDoc {
    let mut doc = DiagDoc::warning(
        W_INEXACT_MAP_KEY,
        span,
        format!("using `{key_level}` float value as a collection/map key"),
    )
    .with_note("rounded floats make lookup keys fragile across mathematically equal expressions")
    .with_repair(
        RepairOption::single(
            span,
            "int(key)",
            "use an exact `int` or `rat` collection key",
        )
        .with_safety(RepairSafety::ApiChanging),
    );
    for step in collect_derivation_steps(origins, origin_id) {
        doc = doc.with_derivation_step(step.span, step.message);
    }
    doc
}

/// Iteratively collects all distinct provenance sites reachable from `root` in
/// `O(reachable)` time, ordered canonically by `(span, kind, detail)`.
fn collect_derivation_steps(origins: &OriginArena, root: Option<OriginId>) -> Vec<DerivationStep> {
    let Some(start) = root else {
        return Vec::new();
    };
    let mut seen: FastHashSet<OriginId> = FastHashSet::default();
    let mut stack = vec![start];
    let mut sites: Vec<(Span, PrecisionOriginKind, PrecisionLevel, String)> = Vec::new();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let Some(node) = origins.get(id) else {
            continue;
        };
        match node {
            OriginNode::Site {
                kind,
                span,
                level,
                detail,
                parent,
            } => {
                sites.push((*span, *kind, level.clone(), detail.clone()));
                if let Some(p) = parent {
                    stack.push(*p);
                }
            }
            OriginNode::Join { left, right } => {
                stack.push(*right);
                stack.push(*left);
            }
        }
    }
    sites.sort_by(|a, b| (a.0, a.1, &a.3).cmp(&(b.0, b.1, &b.3)));
    sites.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1 && a.3 == b.3);
    sites
        .into_iter()
        .map(|(span, kind, level, detail)| {
            let msg = if detail.is_empty() {
                format!("{} introduced `{level}`", kind.label())
            } else {
                format!("{} (`{detail}`) introduced `{level}`", kind.label())
            };
            DerivationStep::new(Some(span), msg)
        })
        .collect()
}
