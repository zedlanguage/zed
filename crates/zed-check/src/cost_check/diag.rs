//! Permanent diagnostic codes, [`CostRefusal`] payloads, and [`DiagDoc`] +
//! verified [`RepairOption`] synthesis for `zed-check::cost_check` (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption};
use zed_span::Span;

use super::annot::ParsedFnCostClaims;
use super::expr::CostExpr;
use super::expr_dom::{at_most_dominates, big_o_dominates, little_o_dominates};
use super::{CostClaim, CostClaimKind, CostFacetSummary};

/// Bare `@cost(expr)` without `O(...)`, `o(...)`, or `atMost(...)` wrapper.
pub const E_COST_BARE_EXPR: &str = "E_COST_BARE_EXPR";
/// Lower-bound `Omega(...)` or tight-bound `Theta(...)` refused in `@cost(...)`.
pub const E_COST_LOWER_BOUND: &str = "E_COST_LOWER_BOUND";
/// `@cost(#unbounded)` refused under `@cost(#required);` or explicit bound check.
pub const E_COST_UNBOUNDED_CLAIM: &str = "E_COST_UNBOUNDED_CLAIM";
/// Wall-clock time unit inside `@cost(...)` (repaired to `@timeout(...)`).
pub const E_COST_TIME_UNIT: &str = "E_COST_TIME_UNIT";
/// Function (including `main`) missing `@cost(...)` under unit-level `@cost(#required);`.
pub const E_COST_REQUIRED_MISSING: &str = "E_COST_REQUIRED_MISSING";
/// Super-linearithmic cost (`> O(n log n)`) without `reason: "..."` under `@cost(#required);`.
pub const E_COST_REASON_REQUIRED: &str = "E_COST_REASON_REQUIRED";
/// Derived work or depth exceeds the declared `@cost` claim.
pub const E_COST_CLAIM_EXCEEDED: &str = "E_COST_CLAIM_EXCEEDED";
/// `@noalloc`, `@preallocated`, `@fused`, or `@stack` contract violated.
pub const E_COST_MEMORY_CONTRACT: &str = "E_COST_MEMORY_CONTRACT";
/// Malformed `@cost` / memory annotation syntax or unsupported size variable.
pub const E_COST_INVALID_ANNOT: &str = "E_COST_INVALID_ANNOT";
/// Structurally invalid `@equivalent(...)` dispatch switch.
pub const E_EQUIV_INVALID: &str = "E_EQUIV_INVALID";
/// Non-strict warning when `@equivalent` omits `inputs:` generator.
pub const W_EQUIV_MISSING_INPUTS: &str = "W_EQUIV_MISSING_INPUTS";

/// Structured cost-plan diagnostic refusal or warning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CostRefusal {
    /// Bare `@cost(expr)` without `O`/`o`/`atMost` wrapper.
    BareCostExpr {
        /// Span of the bare expression.
        span: Span,
        /// Brief source rendering of the expression.
        rendered: String,
        /// Machine-applicable repair suggestion `@cost(O(<expr>))`.
        repair_wrapped: String,
    },
    /// `Omega(...)` or `Theta(...)` refused in `@cost(...)`.
    LowerBoundRefused {
        /// Span of the lower-bound call.
        span: Span,
        /// Offending binder name (`"Omega"` or `"Theta"`).
        found: String,
        /// Machine-applicable repair suggestion `O(<expr>)`.
        repair_big_o: String,
    },
    /// `@cost(#unbounded)` refused.
    UnboundedClaim {
        /// Span of `#unbounded`.
        span: Span,
    },
    /// Wall-clock time unit used inside `@cost(...)`.
    TimeUnitInCost {
        /// Span of the time-unit expression.
        span: Span,
        /// Offending unit string (e.g. `"ms"`).
        unit: String,
        /// Machine-applicable repair suggestion `@timeout(<expr>)`.
        repair_timeout: String,
    },
    /// Function missing `@cost(...)` under unit-level `@cost(#required);`.
    RequiredMissing {
        /// Function span.
        span: Span,
        /// Function name.
        fn_name: String,
    },
    /// Super-linearithmic cost without `reason: "..."` under `@cost(#required);`.
    ReasonRequired {
        /// Annotation/function span.
        span: Span,
        /// Function name.
        fn_name: String,
    },
    /// Derived work or depth exceeds the declared claim.
    ClaimExceeded {
        /// Annotation/function span.
        span: Span,
        /// Function name.
        fn_name: String,
        /// `"work"` or `"depth"`.
        axis: &'static str,
    },
    /// `@noalloc`, `@preallocated`, `@fused`, or `@stack` contract violated.
    MemoryContract {
        /// Span of the annotation or function.
        span: Span,
        /// Contract name (`"noalloc"`, `"preallocated"`, `"fused"`, `"stack"`).
        contract: &'static str,
        /// Plain-English explanation.
        detail: String,
    },
    /// Malformed annotation syntax or invalid size variable.
    InvalidAnnot {
        /// Annotation span.
        span: Span,
        /// Plain-English explanation.
        detail: String,
    },
    /// Structurally invalid `@equivalent` switch.
    EquivalentInvalid {
        /// Annotation or condition span.
        span: Span,
        /// Plain-English explanation.
        detail: String,
    },
    /// Warning when `@equivalent` omits `inputs:` in non-strict mode.
    EquivalentMissingInputsWarning {
        /// Annotation span.
        span: Span,
    },
}

impl CostRefusal {
    /// Returns the stable permanent diagnostic code for this refusal/warning.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        match self {
            Self::BareCostExpr { .. } => E_COST_BARE_EXPR,
            Self::LowerBoundRefused { .. } => E_COST_LOWER_BOUND,
            Self::UnboundedClaim { .. } => E_COST_UNBOUNDED_CLAIM,
            Self::TimeUnitInCost { .. } => E_COST_TIME_UNIT,
            Self::RequiredMissing { .. } => E_COST_REQUIRED_MISSING,
            Self::ReasonRequired { .. } => E_COST_REASON_REQUIRED,
            Self::ClaimExceeded { .. } => E_COST_CLAIM_EXCEEDED,
            Self::MemoryContract { .. } => E_COST_MEMORY_CONTRACT,
            Self::InvalidAnnot { .. } => E_COST_INVALID_ANNOT,
            Self::EquivalentInvalid { .. } => E_EQUIV_INVALID,
            Self::EquivalentMissingInputsWarning { .. } => W_EQUIV_MISSING_INPUTS,
        }
    }

    /// Returns `true` iff this entry is a warning rather than a hard error.
    #[must_use]
    pub const fn is_warning(&self) -> bool {
        matches!(self, Self::EquivalentMissingInputsWarning { .. })
    }

    /// Converts this refusal into a structured [`DiagDoc`] with machine-applicable [`RepairOption`].
    #[must_use]
    pub fn to_diag(&self) -> DiagDoc {
        match self {
            Self::BareCostExpr {
                span,
                rendered,
                repair_wrapped,
            } => DiagDoc::error(
                E_COST_BARE_EXPR,
                *span,
                format!(
                    "`@cost({rendered})` requires an explicit `O(...)`, `o(...)`, \
                    or `atMost(...)` wrapper"
                ),
            )
            .with_repair(RepairOption::single(
                *span,
                repair_wrapped.clone(),
                "wrap bound in `O(...)`",
            )),
            Self::LowerBoundRefused {
                span,
                found,
                repair_big_o,
            } => DiagDoc::error(
                E_COST_LOWER_BOUND,
                *span,
                format!(
                    "`{found}(...)` lower/tight bounds are refused in `@cost`; declare an upper \
                    bound `O(...)`"
                ),
            )
            .with_repair(RepairOption::single(
                *span,
                repair_big_o.clone(),
                "replace with `O(...)` upper bound",
            )),
            Self::UnboundedClaim { span } => DiagDoc::error(
                E_COST_UNBOUNDED_CLAIM,
                *span,
                "`@cost(#unbounded)` is refused; prove a finite symbolic bound or add `@fuel(...)`",
            ),
            Self::TimeUnitInCost {
                span,
                unit,
                repair_timeout,
            } => DiagDoc::error(
                E_COST_TIME_UNIT,
                *span,
                format!(
                    "wall-clock time unit `{unit}` is forbidden in `@cost`; use `@timeout(...)` \
                    for wall-clock budgets"
                ),
            )
            .with_repair(RepairOption::single(
                *span,
                repair_timeout.clone(),
                "replace with `@timeout(...)`",
            )),
            Self::RequiredMissing { span, fn_name } => DiagDoc::error(
                E_COST_REQUIRED_MISSING,
                *span,
                format!(
                    "function `{fn_name}` is missing a `@cost(...)` declaration under \
                    `@cost(#required);`"
                ),
            ),
            Self::ReasonRequired { span, fn_name } => DiagDoc::error(
                E_COST_REASON_REQUIRED,
                *span,
                format!(
                    "super-linearithmic function `{fn_name}` requires `reason: \"...\"` under \
                    `@cost(#required);`"
                ),
            ),
            Self::ClaimExceeded {
                span,
                fn_name,
                axis,
            } => DiagDoc::error(
                E_COST_CLAIM_EXCEEDED,
                *span,
                format!("derived {axis} of `{fn_name}` exceeds its declared `@cost` bound"),
            ),
            Self::MemoryContract {
                span,
                contract,
                detail,
            } => DiagDoc::error(
                E_COST_MEMORY_CONTRACT,
                *span,
                format!("`@{contract}` contract violated: {detail}"),
            ),
            Self::InvalidAnnot { span, detail } => {
                DiagDoc::error(E_COST_INVALID_ANNOT, *span, detail.clone())
            }
            Self::EquivalentInvalid { span, detail } => {
                DiagDoc::error(E_EQUIV_INVALID, *span, detail.clone())
            }
            Self::EquivalentMissingInputsWarning { span } => DiagDoc::warning(
                W_EQUIV_MISSING_INPUTS,
                *span,
                "`@equivalent` omits `inputs: <generator>`; equivalence is only checked on explicit `cases:`",
            ),
        }
    }
}

pub(super) fn validate_fn_contracts(
    fn_name: &str,
    fn_span: Span,
    claims: &ParsedFnCostClaims,
    facets: &CostFacetSummary,
    unit_cost_required: bool,
    refusals: &mut Vec<CostRefusal>,
) {
    let cspan = claims.cost_span.unwrap_or(fn_span);
    if unit_cost_required && claims.work_claim.is_none() && !claims.has_work_claim_error {
        refusals.push(CostRefusal::RequiredMissing {
            span: fn_span,
            fn_name: fn_name.to_owned(),
        });
    }
    if unit_cost_required
        && claims.work_claim.is_none()
        && facets.cost_with_multipliers.is_unbounded()
    {
        refusals.push(CostRefusal::ClaimExceeded {
            span: cspan,
            fn_name: fn_name.to_owned(),
            axis: "work",
        });
    }
    let super_nlogn = facets.cost_with_multipliers.exceeds_n_log_n()
        || claims
            .work_claim
            .as_ref()
            .is_some_and(|c| c.bound.exceeds_n_log_n());
    if unit_cost_required
        && super_nlogn
        && claims
            .super_linearithmic_reason
            .as_deref()
            .is_none_or(|r| r.trim().is_empty())
    {
        refusals.push(CostRefusal::ReasonRequired {
            span: cspan,
            fn_name: fn_name.to_owned(),
        });
    }
    if let Some(wc) = &claims.work_claim
        && !claim_holds(wc, &facets.cost_with_multipliers)
    {
        refusals.push(CostRefusal::ClaimExceeded {
            span: cspan,
            fn_name: fn_name.to_owned(),
            axis: "work",
        });
    }
    if let Some(dc) = &claims.depth_claim
        && !claim_holds(dc, &facets.depth_with_multipliers)
    {
        refusals.push(CostRefusal::ClaimExceeded {
            span: cspan,
            fn_name: fn_name.to_owned(),
            axis: "depth",
        });
    }
    validate_memory_contract(fn_name, claims, facets, cspan, refusals);
}

fn claim_holds(claim: &CostClaim, derived: &CostExpr) -> bool {
    match claim.kind {
        CostClaimKind::BigO => big_o_dominates(&claim.bound, derived),
        CostClaimKind::LittleO => little_o_dominates(&claim.bound, derived),
        CostClaimKind::AtMost => at_most_dominates(&claim.bound, derived),
    }
}

fn validate_memory_contract(
    fn_name: &str,
    claims: &ParsedFnCostClaims,
    facets: &CostFacetSummary,
    span: Span,
    refusals: &mut Vec<CostRefusal>,
) {
    let mc = claims.memory_contract;
    if mc.noalloc && !facets.alloc_bytes_ub.is_zero() {
        refusals.push(CostRefusal::MemoryContract {
            span,
            contract: "noalloc",
            detail: format!("function `{fn_name}` performs heap allocation"),
        });
    }
    if let Some(limit) = mc.preallocated_bytes {
        match facets.alloc_bytes_ub.eval_const_u64() {
            Some(used) if used <= limit => {}
            _ => refusals.push(CostRefusal::MemoryContract {
                span,
                contract: "preallocated",
                detail: format!(
                    "function `{fn_name}` exceeds static preallocated byte budget ({limit} B)"
                ),
            }),
        }
    }
    if mc.fused && !facets.fused {
        refusals.push(CostRefusal::MemoryContract {
            span,
            contract: "fused",
            detail: format!("function `{fn_name}` materializes an intermediate collection"),
        });
    }
    if let Some(limit) = mc.stack_bytes_limit
        && facets.stack_bytes_ub > limit
    {
        refusals.push(CostRefusal::MemoryContract {
            span,
            contract: "stack",
            detail: format!(
                "function `{fn_name}` stack usage ({} B) exceeds `@stack(bytes: {limit})`",
                facets.stack_bytes_ub
            ),
        });
    }
}
