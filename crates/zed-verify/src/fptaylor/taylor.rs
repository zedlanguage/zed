//! Strictly iterative `O(V + E)` first-order symbolic Taylor error verifier
//! with sound second-order remainder `R2` (`design/04-05 §4.3`).
//!
//! Uses stack-allocated outward-rounded `DyadicInterval` arithmetic (`O(1)`
//! fixed-size `i128` ops per node, zero `BigInt` allocations inside the loop)
//! and fails closed on exponent overflow, invalid `FixedFormat`, or fixed-point
//! range overflow.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_num::Rat;

use super::dyadic::Dyadic;
use super::dyadic_iv::DyadicInterval;
use super::fixed::fixed_range;
use super::interval::RatInterval;
use super::taylor_ops::{backprop_adjoints, eval_exact_node, eval_perturbed_step};
use super::{ErrorBudget, FpFormat, FpNode, FpOp, FpTaylorDag, FpTaylorError, WitnessPoint};

/// Verified symbolic Taylor error-bound report for one [`FpTaylorDag`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FpTaylorReport {
    /// Sound exact real output interval `f(X)`.
    pub value_interval: RatInterval,
    /// First-order symbolic Taylor bound `sum |df/dd_i| * eps_rel + |df/de_j| * eps_abs`.
    pub first_order_error: Rat,
    /// Sound higher-order remainder `R2(X)` (never dropped).
    pub remainder_error: Rat,
    /// Proved total absolute error bound `first_order_error + remainder_error`.
    pub total_abs_error: Rat,
    /// Proved total relative error bound when `0 ∉ f(X)` (`None` if `0 ∈ f(X)`).
    pub total_rel_error: Option<Rat>,
    /// Number of verified DAG nodes.
    pub node_count: usize,
    /// Per-node sound value intervals `V_i` (internal dyadic representation).
    pub(crate) node_intervals: Vec<DyadicInterval>,
    /// Per-node worst-case error radii `e_i`.
    pub(crate) node_error_radii: Vec<Dyadic>,
    /// Per-node reverse adjoint intervals `A_i = df/du_i`.
    pub(crate) node_adjoints: Vec<DyadicInterval>,
}

/// Runs the full `O(V + E)` symbolic Taylor analysis and verifies `budget`.
pub fn verify_fptaylor_dag(
    dag: &FpTaylorDag,
    budget: &ErrorBudget,
) -> Result<FpTaylorReport, FpTaylorError> {
    validate_budget(budget)?;
    let report = analyze_fptaylor_dag(dag)?;
    check_budget_against_report(dag, &report, budget)?;
    Ok(report)
}

/// Computes sound value intervals, first-order sensitivities, and `R2` without checking a budget.
pub(crate) fn analyze_fptaylor_dag(dag: &FpTaylorDag) -> Result<FpTaylorReport, FpTaylorError> {
    if dag.nodes.is_empty() {
        return Err(FpTaylorError::EmptyDag);
    }
    let n = dag.nodes.len();
    let mut vals: Vec<DyadicInterval> = Vec::with_capacity(n);
    let mut errs: Vec<Dyadic> = Vec::with_capacity(n);
    let mut local_rem: Vec<Dyadic> = Vec::with_capacity(n);
    let mut eps_rels: Vec<Dyadic> = Vec::with_capacity(n);
    let mut eps_abss: Vec<Dyadic> = Vec::with_capacity(n);

    for (idx, node) in dag.nodes.iter().enumerate() {
        let id = u32::try_from(idx).unwrap_or(u32::MAX);
        validate_node_operands(id, node)?;
        let (er, ea) = node_rounding_params(id, node, dag)?;
        let exact_iv = eval_exact_node(id, &node.op, &vals)?;
        if exact_iv.is_overflow() {
            return Err(overflow_err(id));
        }
        let (delta_g, nl_rem) = eval_perturbed_step(id, &node.op, &vals, &errs, exact_iv)?;
        let pert_mag = exact_iv.max_abs().add_hi(delta_g);
        let step_err = delta_g.add_hi(pert_mag.mul_hi(er)).add_hi(ea);
        let rho = nl_rem.add_hi(delta_g.mul_hi(er));
        if step_err.is_overflow() || rho.is_overflow() {
            return Err(overflow_err(id));
        }
        vals.push(exact_iv);
        errs.push(step_err);
        local_rem.push(rho);
        eps_rels.push(er);
        eps_abss.push(ea);
    }

    let mut adjoints = vec![DyadicInterval::ZERO; n];
    adjoints[n - 1] = DyadicInterval::ONE;
    let mut first_order = Dyadic::ZERO;
    let mut remainder = Dyadic::ZERO;

    for idx in (0..n).rev() {
        let id = u32::try_from(idx).unwrap_or(u32::MAX);
        let adj = adjoints[idx];
        let sens_rel = adj.mul(vals[idx]).max_abs();
        let sens_abs = adj.max_abs();
        let term1 = sens_rel
            .mul_hi(eps_rels[idx])
            .add_hi(sens_abs.mul_hi(eps_abss[idx]));
        first_order = first_order.add_hi(term1);
        remainder = remainder.add_hi(sens_abs.mul_hi(local_rem[idx]));
        if adj.is_overflow() || first_order.is_overflow() || remainder.is_overflow() {
            return Err(overflow_err(id));
        }
        backprop_adjoints(id, &dag.nodes[idx].op, &vals, &errs, adj, &mut adjoints)?;
    }

    check_fixed_node_ranges(dag, &vals, &errs, &adjoints)?;
    let total_abs_d = first_order.add_hi(remainder);
    let out_d = vals[n - 1];
    let min_out = out_d.min_abs();
    let total_rel_d = if min_out.is_positive() {
        Some(total_abs_d.div_hi(min_out))
    } else {
        None
    };
    if total_abs_d.is_overflow() || total_rel_d.is_some_and(Dyadic::is_overflow) {
        return Err(overflow_err(u32::try_from(n - 1).unwrap_or(0)));
    }

    Ok(FpTaylorReport {
        value_interval: out_d.to_rat_interval(),
        first_order_error: first_order.to_rat_hi(),
        remainder_error: remainder.to_rat_hi(),
        total_abs_error: total_abs_d.to_rat_hi(),
        total_rel_error: total_rel_d.map(Dyadic::to_rat_hi),
        node_count: n,
        node_intervals: vals,
        node_error_radii: errs,
        node_adjoints: adjoints,
    })
}

fn float_max_finite(format: FpFormat) -> Option<Dyadic> {
    use zed_num::FloatFormat;
    match format {
        FpFormat::F16 | FpFormat::ExtFloat(FloatFormat::F16) => Some(Dyadic::norm_lo(2047, 5)),
        FpFormat::Bf16 | FpFormat::ExtFloat(FloatFormat::Bf16) => Some(Dyadic::norm_lo(255, 120)),
        FpFormat::F32 | FpFormat::ExtFloat(FloatFormat::F32) => {
            Some(Dyadic::norm_lo((1_i128 << 24) - 1, 104))
        }
        FpFormat::F64 | FpFormat::ExtFloat(FloatFormat::F64) => {
            Some(Dyadic::norm_lo((1_i128 << 53) - 1, 971))
        }
        FpFormat::ExtFloat(FloatFormat::F128) => Some(Dyadic::norm_lo((1_i128 << 113) - 1, 16_271)),
        FpFormat::ExtFloat(FloatFormat::Tf32) => Some(Dyadic::norm_lo(2047, 117)),
        FpFormat::ExtFloat(FloatFormat::F8E4M3 | FloatFormat::F8E4M3Fnuz) => {
            Some(Dyadic::norm_lo(15, 4))
        }
        FpFormat::ExtFloat(FloatFormat::F8E4M3Fn) => Some(Dyadic::norm_lo(14, 5)),
        FpFormat::ExtFloat(FloatFormat::F8E5M2 | FloatFormat::F8E5M2Fnuz) => {
            Some(Dyadic::norm_lo(7, 13))
        }
        FpFormat::ExtFloat(FloatFormat::F6E2M3) => Some(Dyadic::norm_lo(15, -1)),
        FpFormat::ExtFloat(FloatFormat::F6E3M2) => Some(Dyadic::norm_lo(7, 2)),
        FpFormat::ExtFloat(FloatFormat::F4E2M1) => Some(Dyadic::norm_lo(3, 1)),
        FpFormat::ExtFloat(FloatFormat::E8M0) => Some(Dyadic::norm_lo(1, 127)),
        FpFormat::Exact | FpFormat::Fixed(_) => None,
    }
}

fn check_fixed_node_ranges(
    dag: &FpTaylorDag,
    vals: &[DyadicInterval],
    errs: &[Dyadic],
    adjoints: &[DyadicInterval],
) -> Result<(), FpTaylorError> {
    for (idx, node) in dag.nodes.iter().enumerate() {
        if let Some(max_fin) = float_max_finite(node.format) {
            let pert_d = vals[idx].inflate(errs[idx]);
            let node_id = u32::try_from(idx).unwrap_or(u32::MAX);
            if pert_d.is_overflow() {
                return Err(overflow_err(node_id));
            }
            if pert_d.max_abs() > max_fin {
                return Err(FpTaylorError::DomainViolation {
                    op: "float_overflow",
                    node: node_id,
                    interval: pert_d.to_rat_interval(),
                });
            }
            if matches!(node.format, FpFormat::ExtFloat(zed_num::FloatFormat::E8M0))
                && !pert_d.lo.is_positive()
            {
                return Err(FpTaylorError::DomainViolation {
                    op: "e8m0_non_positive",
                    node: node_id,
                    interval: pert_d.to_rat_interval(),
                });
            }
            continue;
        }
        let FpFormat::Fixed(fmt) = node.format else {
            continue;
        };
        if let Some(range) = fixed_range(fmt) {
            let pert_d = vals[idx].inflate(errs[idx]);
            if pert_d.is_overflow() {
                return Err(overflow_err(u32::try_from(idx).unwrap_or(u32::MAX)));
            }
            let pert = pert_d.to_rat_interval();
            if pert.lo < range.lo || pert.hi > range.hi {
                let req_m = super::fixed::required_int_bits(&pert, fmt.frac_bits, fmt.signed)
                    .unwrap_or(u16::MAX);
                return Err(FpTaylorError::FixedOverflow {
                    node: u32::try_from(idx).unwrap_or(u32::MAX),
                    required_int_bits: req_m,
                    declared_int_bits: fmt.int_bits,
                    interval: pert,
                    witness: worst_case_corner(dag, adjoints),
                });
            }
        }
    }
    Ok(())
}

fn overflow_err(node: u32) -> FpTaylorError {
    FpTaylorError::DomainViolation {
        op: "overflow",
        node,
        interval: RatInterval::from_i64(0),
    }
}

fn validate_budget(budget: &ErrorBudget) -> Result<(), FpTaylorError> {
    let check_pos = |r: &Rat, msg: &'static str| {
        if !r.is_positive() {
            Err(FpTaylorError::InvalidParameter {
                node: u32::MAX,
                reason: msg,
            })
        } else {
            Ok(())
        }
    };
    match budget {
        ErrorBudget::Abs(a) => check_pos(a, "absErr budget must be strictly positive"),
        ErrorBudget::Rel(r) => check_pos(r, "relErr budget must be strictly positive"),
        ErrorBudget::Both { abs, rel } => {
            check_pos(abs, "absErr budget must be strictly positive")?;
            check_pos(rel, "relErr budget must be strictly positive")
        }
    }
}

fn check_budget_against_report(
    dag: &FpTaylorDag,
    report: &FpTaylorReport,
    budget: &ErrorBudget,
) -> Result<(), FpTaylorError> {
    let last_id = u32::try_from(dag.nodes.len().saturating_sub(1)).unwrap_or(0);
    match budget {
        ErrorBudget::Abs(max_abs) => {
            if report.total_abs_error > *max_abs {
                return Err(FpTaylorError::BudgetExceeded {
                    proved: report.total_abs_error.clone(),
                    budget: max_abs.clone(),
                    witness: worst_case_corner(dag, &report.node_adjoints),
                });
            }
        }
        ErrorBudget::Rel(max_rel) => {
            let Some(proved_rel) = &report.total_rel_error else {
                return Err(FpTaylorError::DerivativeSingularity {
                    op: "relErr",
                    node: last_id,
                    interval: report.value_interval.clone(),
                });
            };
            if proved_rel > max_rel {
                return Err(FpTaylorError::BudgetExceeded {
                    proved: proved_rel.clone(),
                    budget: max_rel.clone(),
                    witness: worst_case_corner(dag, &report.node_adjoints),
                });
            }
        }
        ErrorBudget::Both { abs, rel } => {
            check_budget_against_report(dag, report, &ErrorBudget::Abs(abs.clone()))?;
            check_budget_against_report(dag, report, &ErrorBudget::Rel(rel.clone()))?;
        }
    }
    Ok(())
}

/// Builds a deterministic worst-case input corner guided by adjoint signs in `O(V + I log I)`.
pub(crate) fn worst_case_corner(dag: &FpTaylorDag, adjoints: &[DyadicInterval]) -> WitnessPoint {
    let mut by_index: BTreeMap<u32, Rat> = BTreeMap::new();
    for (idx, node) in dag.nodes.iter().enumerate() {
        if let FpOp::Input { index, domain } = &node.op {
            let pick = if adjoints.get(idx).is_some_and(|a| a.hi.abs() >= a.lo.abs()) {
                domain.hi.clone()
            } else {
                domain.lo.clone()
            };
            by_index.insert(*index, pick);
        }
    }
    WitnessPoint {
        inputs: by_index.into_iter().collect(),
    }
}

fn validate_node_operands(id: u32, node: &FpNode) -> Result<(), FpTaylorError> {
    let check = |op: u32| {
        if op >= id {
            Err(FpTaylorError::InvalidOperand {
                node: id,
                operand: op,
            })
        } else {
            Ok(())
        }
    };
    match &node.op {
        FpOp::Input { domain, .. } => {
            if domain.lo > domain.hi {
                return Err(FpTaylorError::InvalidParameter {
                    node: id,
                    reason: "input interval has lo > hi",
                });
            }
            Ok(())
        }
        FpOp::Const(_) => Ok(()),
        FpOp::Neg(a)
        | FpOp::Abs(a)
        | FpOp::Sqrt(a)
        | FpOp::Exp(a)
        | FpOp::Log(a)
        | FpOp::Sin(a)
        | FpOp::Cos(a) => check(*a),
        FpOp::Add(a, b) | FpOp::Sub(a, b) | FpOp::Mul(a, b) | FpOp::Div(a, b) => {
            check(*a)?;
            check(*b)
        }
        FpOp::Fma(a, b, c) => {
            check(*a)?;
            check(*b)?;
            check(*c)
        }
    }
}

fn neg_abs_is_lossless(src: FpFormat, dst: FpFormat) -> bool {
    dst == FpFormat::Exact
        || src == dst
        || matches!(
            (src, dst),
            (
                FpFormat::F16 | FpFormat::Bf16,
                FpFormat::F32 | FpFormat::F64
            ) | (FpFormat::F32, FpFormat::F64)
        )
}

fn node_rounding_params(
    id: u32,
    node: &FpNode,
    dag: &FpTaylorDag,
) -> Result<(Dyadic, Dyadic), FpTaylorError> {
    if let FpFormat::Fixed(fmt) = node.format
        && !fmt.is_valid()
    {
        return Err(FpTaylorError::InvalidParameter {
            node: id,
            reason: "invalid Fixed(m, n) bit widths",
        });
    }
    let free = match &node.op {
        FpOp::Neg(a) => {
            !matches!(node.format, FpFormat::ExtFloat(zed_num::FloatFormat::E8M0))
                && neg_abs_is_lossless(dag.nodes[*a as usize].format, node.format)
        }
        FpOp::Abs(a) => neg_abs_is_lossless(dag.nodes[*a as usize].format, node.format),
        _ => node.is_rounding_free(),
    };
    let mut rel = if free {
        Dyadic::ZERO
    } else {
        node.format
            .unit_roundoff_neg_exp2()
            .map_or(Dyadic::ZERO, |k| Dyadic::pow2(-i32::from(k)))
    };
    let mut abs = if free {
        Dyadic::ZERO
    } else {
        node.format
            .abs_error_neg_exp2()
            .map_or(Dyadic::ZERO, |k| Dyadic::pow2(-i32::from(k)))
    };
    if let Some(er) = &node.extra_rel_err {
        if er.is_negative() {
            return Err(FpTaylorError::InvalidParameter {
                node: id,
                reason: "extra_rel_err must be non-negative",
            });
        }
        rel = rel.add_hi(Dyadic::from_rat_hi(er));
    }
    if let Some(ea) = &node.extra_abs_err {
        if ea.is_negative() {
            return Err(FpTaylorError::InvalidParameter {
                node: id,
                reason: "extra_abs_err must be non-negative",
            });
        }
        abs = abs.add_hi(Dyadic::from_rat_hi(ea));
    }
    if rel.is_overflow() || abs.is_overflow() {
        return Err(overflow_err(id));
    }
    Ok((rel, abs))
}
