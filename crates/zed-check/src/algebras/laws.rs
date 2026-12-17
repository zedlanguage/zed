//! Same-carrier upward embedding, float reassociation guards, and reduction /
//! fold ordering laws for Hurwitz division algebras (`design/04-05 §8.1`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_span::Span;

use super::model::{
    AlgebraType, DivisionAlgebraKind, ReductionDecision, ReductionKind, ReductionOp, ScalarCarrier,
};
use super::{E_ALG_CARRIER_MISMATCH, E_ALG_FLOAT_LAW_REASSOC, E_ALG_NONASSOC_REDUCTION};

/// Enforces upward embedding strictly within the **same** scalar carrier `T`
/// (`T -> complex(T) -> quat(T) -> oct(T)`), rejecting mismatched carriers
/// (`complex(f32) * f64`) with explicit conversion repairs.
pub fn embed_same_carrier(
    lhs: &AlgebraType,
    rhs: &AlgebraType,
    span: Span,
) -> Result<(DivisionAlgebraKind, ScalarCarrier), Box<DiagDoc>> {
    if lhs.carrier != rhs.carrier {
        let lc = lhs.carrier.display_name();
        let rc = rhs.carrier.display_name();
        let mut diag = DiagDoc::error(
            E_ALG_CARRIER_MISMATCH,
            span,
            format!(
                "cannot combine `{}` ({lc}) with `{}` ({rc}): upward embedding requires identical \
                    scalar carriers",
                lhs.kind.display_name(),
                rhs.kind.display_name(),
            ),
        )
        .with_note(
            "mixed division-algebra operations embed strictly within one carrier `T -> \
            complex(T) -> quat(T) -> oct(T)`",
        );
        diag = diag.with_repair(RepairOption::single(
            span,
            format!("{rc}(lhs)"),
            format!("convert both operands to `{rc}`"),
        ));
        diag = diag.with_repair(RepairOption::single(
            span,
            format!("{lc}(rhs)"),
            format!("convert both operands to `{lc}`"),
        ));
        return Err(Box::new(diag));
    }
    Ok((lhs.kind.max(rhs.kind), lhs.carrier))
}

/// Enforces that algebraic reassociation is **never** performed on IEEE floats
/// without explicit opt-in (`laws: #reals` / `@approx`), and **never** performed
/// on non-associative `oct(T)` multiplication.
pub fn check_reassociation_allowed(
    ty: &AlgebraType,
    op: ReductionOp,
    opt_in_reals: bool,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    let flags = ty.flags();
    match op {
        ReductionOp::Add => {
            if flags.licenses_add_reassociation(opt_in_reals) {
                Ok(())
            } else {
                Err(float_reassoc_diag("additive", ty.carrier, span))
            }
        }
        ReductionOp::Mul => {
            if !flags.mul_assoc {
                return Err(Box::new(
                    DiagDoc::error(
                        E_ALG_NONASSOC_REDUCTION,
                        span,
                        format!(
                            "multiplication on `oct({})` is non-associative and cannot be reassociated",
                            ty.carrier.display_name(),
                        ),
                    )
                    .with_note("octonions are alternative and power-associative (`x^n`), but `(a * b) \
                        * c != a * (b * c)` in general")
                    .with_repair(RepairOption::single(
                        span,
                        "foldl",
                        "parenthesize explicitly or use `foldl`",
                    )),
                ));
            }
            if flags.licenses_mul_reassociation(opt_in_reals) {
                Ok(())
            } else {
                Err(float_reassoc_diag("multiplicative", ty.carrier, span))
            }
        }
    }
}

fn float_reassoc_diag(kind: &str, carrier: ScalarCarrier, span: Span) -> Box<DiagDoc> {
    Box::new(
        DiagDoc::error(
            E_ALG_FLOAT_LAW_REASSOC,
            span,
            format!(
                "{kind} reassociation is forbidden on IEEE float carrier `{}` without explicit opt-in",
                carrier.display_name(),
            ),
        )
        .with_note("over float carriers, `exact_ring_laws` is false and IEEE 754 rounding does not \
            license reassociation")
        .with_repair(
            RepairOption::single(span, "laws: #reals", "opt in explicitly with `laws: #reals`")
                .with_safety(RepairSafety::PrecisionOrOrderRelaxing),
        ),
    )
}

/// Checks reduction / fold ordering laws for `+` and `*` over any Hurwitz
/// division algebra (`design/04-05 §8.1`).
pub fn check_reduction_op(
    ty: &AlgebraType,
    red_kind: ReductionKind,
    op: ReductionOp,
    opt_in_reals: bool,
    span: Span,
) -> Result<ReductionDecision, Box<DiagDoc>> {
    if matches!(
        red_kind,
        ReductionKind::OrderedFoldL | ReductionKind::OrderedFoldR
    ) {
        return Ok(ReductionDecision::SequentialFoldOnly);
    }
    let flags = ty.flags();
    match op {
        ReductionOp::Add => {
            if flags.licenses_add_reassociation(opt_in_reals) {
                Ok(ReductionDecision::CommutativeAssociative)
            } else {
                Ok(ReductionDecision::SequentialFoldOnly)
            }
        }
        ReductionOp::Mul => {
            if flags.rejects_unordered_mul_reduction() {
                return Err(Box::new(
                    DiagDoc::error(
                        E_ALG_NONASSOC_REDUCTION,
                        span,
                        format!(
                            "order-independent reduction `>< (*)` is rejected on non-associative `oct({})`",
                            ty.carrier.display_name(),
                        ),
                    )
                    .with_note("octonion multiplication is neither commutative nor associative; use \
                        `foldl` or `foldr` to specify grouping")
                    .with_repair(RepairOption::single(
                        span,
                        "foldl",
                        "replace `>< (*)` with left-associative `foldl`",
                    ))
                    .with_repair(RepairOption::single(
                        span,
                        "foldr",
                        "replace `>< (*)` with right-associative `foldr`",
                    )),
                ));
            }
            if flags.requires_ordered_mul_reduction() {
                if flags.licenses_mul_reassociation(opt_in_reals) {
                    Ok(ReductionDecision::OrderedAssociativeReadsLevelOrder)
                } else {
                    Ok(ReductionDecision::SequentialFoldOnly)
                }
            } else if flags.licenses_mul_reassociation(opt_in_reals) {
                Ok(ReductionDecision::CommutativeAssociative)
            } else {
                Ok(ReductionDecision::SequentialFoldOnly)
            }
        }
    }
}
