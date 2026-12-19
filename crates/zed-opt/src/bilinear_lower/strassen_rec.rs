//! Exact rational multi-level recursive Strassen–Winograd floating-point
//! rounding error bounds (`R7-02b/approx-math`).

#![forbid(unsafe_code)]

use zed_num::{Int, Rat};
use zed_verify::fptaylor::{ErrorBudget, FpTaylorError, WitnessPoint};

use super::types::{BilinearLowerError, FloatStrassenSpec};

/// Computes an exact rational entrywise upper bound on the rounding error of
/// recursive Strassen–Winograd matrix multiplication of dimension `problem_size`
/// with leaf crossover `crossover_n` (Higham recursive Winograd amplification).
pub(super) fn recursive_strassen_error_bounds(
    spec: &FloatStrassenSpec,
    problem_size: u64,
    crossover_n: u64,
    base_2x2_abs: &Rat,
) -> Result<(Rat, Option<Rat>), BilinearLowerError> {
    let max_a = spec.a_domain.lo.abs().max(spec.a_domain.hi.abs());
    let max_b = spec.b_domain.lo.abs().max(spec.b_domain.hi.abs());
    let mag_ab = max_a.mul(&max_b);
    let u = spec.format.unit_roundoff();
    let leaf_cap = (crossover_n / 2).max(1);
    let mut levels = 0u32;
    let mut leaf_dim = problem_size;
    while leaf_dim > leaf_cap && levels < 64 {
        leaf_dim = leaf_dim.div_ceil(2);
        levels += 1;
    }
    if levels == 0 {
        leaf_dim = problem_size.div_ceil(2);
        levels = 1;
    }

    // Exact schoolbook leaf error coefficient: gamma_b * b where gamma_b = (b*u)/(1 - b*u).
    let b_rat = Rat::from_int(Int::from(leaf_dim));
    let bu = b_rat.mul(&u);
    let one = Rat::from_int(Int::one());
    if bu.add(&bu) >= one {
        let huge = Rat::from_int(Int::from(problem_size));
        return Err(BilinearLowerError::FpTaylorVerification(
            FpTaylorError::BudgetExceeded {
                proved: huge,
                budget: budget_display_limit(&spec.budget),
                witness: strassen_corner_witness(spec),
            },
        ));
    }
    let denom = one.sub(&bu);
    let gamma_b = bu.div(&denom).ok().unwrap_or(bu);
    let mut coeff = gamma_b.mul(&b_rat);

    // Exact Winograd per-level amplification: max output combines 4 of 7 products
    // with entry magnification 1 + 9 + 4 + 4 = 18 plus S/T formation & recombination rounding.
    let c18 = Rat::from_int(Int::from(18));
    let c89 = Rat::from_int(Int::from(89));
    let c29 = Rat::from_int(Int::from(29));
    let u_sq = u.mul(&u);
    let level_add_factor = c89.mul(&u).add(&c29.mul(&u_sq));
    let mut cur_dim = leaf_dim;
    for _ in 0..levels {
        let m_rat = Rat::from_int(Int::from(cur_dim));
        coeff = c18.mul(&coeff).add(&m_rat.mul(&level_add_factor));
        cur_dim = cur_dim.saturating_mul(2);
    }

    let mut total_abs = coeff.mul(&mag_ab);
    if *base_2x2_abs > total_abs {
        total_abs = base_2x2_abs.clone();
    }
    let total_rel = recursive_strassen_rel_bound(spec, problem_size, &total_abs);
    Ok((total_abs, total_rel))
}

fn recursive_strassen_rel_bound(
    spec: &FloatStrassenSpec,
    problem_size: u64,
    total_abs: &Rat,
) -> Option<Rat> {
    let a_nonzero = spec.a_domain.lo.is_positive() || spec.a_domain.hi.is_negative();
    let b_nonzero = spec.b_domain.lo.is_positive() || spec.b_domain.hi.is_negative();
    if !a_nonzero || !b_nonzero {
        return None;
    }
    let min_a = spec.a_domain.lo.abs().min(spec.a_domain.hi.abs());
    let min_b = spec.b_domain.lo.abs().min(spec.b_domain.hi.abs());
    let min_entry = Rat::from_int(Int::from(problem_size))
        .mul(&min_a)
        .mul(&min_b);
    total_abs.div(&min_entry).ok()
}

fn budget_display_limit(budget: &ErrorBudget) -> Rat {
    match budget {
        ErrorBudget::Abs(a) | ErrorBudget::Both { abs: a, .. } => a.clone(),
        ErrorBudget::Rel(r) => r.clone(),
    }
}

fn strassen_corner_witness(spec: &FloatStrassenSpec) -> WitnessPoint {
    let a_w = if spec.a_domain.hi.abs() >= spec.a_domain.lo.abs() {
        spec.a_domain.hi.clone()
    } else {
        spec.a_domain.lo.clone()
    };
    let b_w = if spec.b_domain.hi.abs() >= spec.b_domain.lo.abs() {
        spec.b_domain.hi.clone()
    } else {
        spec.b_domain.lo.clone()
    };
    WitnessPoint {
        inputs: vec![(0, a_w), (4, b_w)],
    }
}

pub(super) fn check_recursive_budget(
    spec: &FloatStrassenSpec,
    total_abs: &Rat,
    total_rel: Option<&Rat>,
) -> Result<(), BilinearLowerError> {
    let rel_limit = match &spec.budget {
        ErrorBudget::Abs(limit) => return check_limit(spec, total_abs, limit),
        ErrorBudget::Rel(limit) => limit,
        ErrorBudget::Both { abs, rel } => {
            check_limit(spec, total_abs, abs)?;
            rel
        }
    };
    let Some(rel) = total_rel else {
        return Err(BilinearLowerError::FpTaylorVerification(
            FpTaylorError::DerivativeSingularity {
                op: "strassen_rel_budget",
                node: 0,
                interval: spec.a_domain.clone(),
            },
        ));
    };
    check_limit(spec, rel, rel_limit)
}

fn check_limit(
    spec: &FloatStrassenSpec,
    proved: &Rat,
    limit: &Rat,
) -> Result<(), BilinearLowerError> {
    if proved > limit {
        return Err(BilinearLowerError::FpTaylorVerification(
            FpTaylorError::BudgetExceeded {
                proved: proved.clone(),
                budget: limit.clone(),
                witness: strassen_corner_witness(spec),
            },
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::error::Error;

    use zed_verify::fptaylor::{FpFormat, RatInterval};

    use super::*;

    #[test]
    fn recursive_strassen_floor_and_missing_rel_singularity() -> Result<(), Box<dyn Error>> {
        let iv = RatInterval::new(Rat::from_int(Int::from(-1)), Rat::from_int(Int::from(1)))
            .ok_or("bad interval")?;
        let spec = FloatStrassenSpec {
            format: FpFormat::F64,
            budget: ErrorBudget::Rel(Rat::from_int(Int::one())),
            a_domain: iv.clone(),
            b_domain: iv,
        };
        let floor = Rat::from_int(Int::from(100));
        let (tot_abs, tot_rel) = recursive_strassen_error_bounds(&spec, 8, 64, &floor)?;
        assert_eq!(tot_abs, floor);
        assert!(tot_rel.is_none());
        assert!(matches!(
            check_recursive_budget(&spec, &tot_abs, tot_rel.as_ref()),
            Err(BilinearLowerError::FpTaylorVerification(
                FpTaylorError::DerivativeSingularity {
                    op: "strassen_rel_budget",
                    ..
                }
            ))
        ));
        let spec_both = FloatStrassenSpec {
            budget: ErrorBudget::Both {
                abs: Rat::from_int(Int::one()),
                rel: Rat::from_int(Int::one()),
            },
            ..spec
        };
        assert!(matches!(
            check_recursive_budget(&spec_both, &tot_abs, tot_rel.as_ref()),
            Err(BilinearLowerError::FpTaylorVerification(
                FpTaylorError::BudgetExceeded { .. }
            ))
        ));
        Ok(())
    }

    #[test]
    fn recursive_strassen_rel_bound_both_and_overflow_guard() -> Result<(), Box<dyn Error>> {
        let pos = RatInterval::new(Rat::from_int(Int::from(1)), Rat::from_int(Int::from(2)))
            .ok_or("pos")?;
        let neg = RatInterval::new(Rat::from_int(Int::from(-4)), Rat::from_int(Int::from(-2)))
            .ok_or("neg")?;
        let spec_both = FloatStrassenSpec {
            format: FpFormat::F64,
            budget: ErrorBudget::Both {
                abs: Rat::from_int(Int::from(10)),
                rel: Rat::from_int(Int::from(10)),
            },
            a_domain: neg.clone(),
            b_domain: pos.clone(),
        };
        let zero = Rat::from_int(Int::zero());
        let (tot_abs, tot_rel) = recursive_strassen_error_bounds(&spec_both, 256, 32, &zero)?;
        assert!(tot_rel.is_some());
        check_recursive_budget(&spec_both, &tot_abs, tot_rel.as_ref())?;
        let spec_tight = FloatStrassenSpec {
            budget: ErrorBudget::Rel(Rat::from_int(Int::zero())),
            a_domain: pos.clone(),
            b_domain: neg,
            ..spec_both
        };
        assert!(matches!(
            check_recursive_budget(&spec_tight, &tot_abs, tot_rel.as_ref()),
            Err(BilinearLowerError::FpTaylorVerification(
                FpTaylorError::BudgetExceeded { .. }
            ))
        ));
        let huge_abs = FloatStrassenSpec {
            format: FpFormat::F32,
            budget: ErrorBudget::Abs(Rat::from_int(Int::one())),
            a_domain: pos.clone(),
            b_domain: pos.clone(),
        };
        assert!(matches!(
            recursive_strassen_error_bounds(&huge_abs, 1 << 24, 1 << 25, &zero),
            Err(BilinearLowerError::FpTaylorVerification(
                FpTaylorError::BudgetExceeded { .. }
            ))
        ));
        let huge_rel = FloatStrassenSpec {
            budget: ErrorBudget::Rel(Rat::from_int(Int::one())),
            ..huge_abs
        };
        assert!(matches!(
            recursive_strassen_error_bounds(&huge_rel, 1 << 24, 1 << 25, &zero),
            Err(BilinearLowerError::FpTaylorVerification(
                FpTaylorError::BudgetExceeded { .. }
            ))
        ));
        Ok(())
    }
}
