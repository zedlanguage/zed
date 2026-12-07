//! Frontend `@approx(...)` budget verification and
//! `@approx(absErr: e, prefer: #fixed)` auto-integerization synthesis
//! (`design/04-05 §4.3, §5`).

#![forbid(unsafe_code)]

use zed_num::Rat;

use super::eval::{EvalSummary, eval_dag};
use super::interval::{container_for_total, iv_inflate, req_int_bits};
use super::{
    ApproxPrefer, ApproxSpec, BoundInterval, CheckedApproxSite, ErrorBoundRefusal,
    LoweredNumericDag, LoweredOp, NumericCarrier, rat_inv_pow2,
};

/// Minimal integer hardware container selected for auto-integerization (`§5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FixedContainer {
    /// 16-bit container (`i16`/`u16`).
    I16,
    /// 32-bit container (`i32`/`u32`).
    I32,
    /// 64-bit container (`i64`/`u64`).
    I64,
    /// 128-bit container (`i128`/`u128`).
    I128,
}

impl FixedContainer {
    /// Bit width of this container.
    #[must_use]
    pub const fn bits(self) -> u16 {
        match self {
            Self::I16 => 16,
            Self::I32 => 32,
            Self::I64 => 64,
            Self::I128 => 128,
        }
    }
}

/// Auto-integerization plan synthesized for `@approx(absErr: e, prefer: #fixed)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixedAutoPlan {
    /// Synthesized integer bits `m`.
    pub int_bits: u16,
    /// Synthesized fractional bits `n` (scale `2^-n`).
    pub frac_bits: u16,
    /// `true` for signed `Fixed(m, n)`, `false` for unsigned `UFixed(m, n)`.
    pub signed: bool,
    /// Minimal output value container (`i16`/`i32`/`i64`/`i128`).
    pub value_container: FixedContainer,
    /// Minimal widening intermediate accumulator container.
    pub accumulator_container: FixedContainer,
    /// Proved worst-case quantization error (`<= abs_err`).
    pub proved_error: Rat,
}

/// Checks `dag` against `spec`, running `@approx(..., prefer: #fixed)` synthesis
/// when requested.
pub fn check_lowered_dag(
    dag: LoweredNumericDag,
    carrier: NumericCarrier,
    spec: ApproxSpec,
) -> Result<CheckedApproxSite, ErrorBoundRefusal> {
    validate_spec_budgets(&spec)?;
    if spec.prefer == ApproxPrefer::Fixed {
        let abs = spec
            .abs_err
            .clone()
            .ok_or_else(|| ErrorBoundRefusal::InvalidBudget {
                span: spec.span,
                detail: "`prefer: #fixed` requires `absErr:`".to_owned(),
            })?;
        let plan = plan_fixed_auto_inner(&dag, &abs, spec.rel_err.as_ref(), true)?;
        let fixed_carrier = NumericCarrier::Fixed {
            int_bits: plan.int_bits,
            frac_bits: plan.frac_bits,
            signed: plan.signed,
        };
        let fixed_dag = rewrite_to_fixed(&dag, fixed_carrier);
        let sum = eval_dag(&fixed_dag)?;
        verify_eval_against_spec(&fixed_dag, &sum, &spec)?;
        let out_iv = sum.vals[fixed_dag.nodes.len() - 1].clone();
        return Ok(CheckedApproxSite {
            spec,
            carrier: fixed_carrier,
            dag: fixed_dag,
            value_interval: out_iv,
            first_order_error: sum.first_order,
            remainder_error: sum.remainder,
            total_abs_error: sum.total_abs,
            total_rel_error: sum.total_rel,
            fixed_plan: Some(plan),
        });
    }

    let eval_dag_input = if let NumericCarrier::Fixed {
        int_bits,
        frac_bits,
        signed,
    } = carrier
    {
        let abs = spec
            .abs_err
            .as_ref()
            .ok_or_else(|| ErrorBoundRefusal::InvalidBudget {
                span: spec.span,
                detail: "`Fixed(m, n)` verification requires `absErr:`".to_owned(),
            })?;
        let _ = verify_fixed_carrier(&dag, int_bits, frac_bits, signed, abs)?;
        rewrite_to_fixed(&dag, carrier)
    } else {
        dag
    };

    let sum = eval_dag(&eval_dag_input)?;
    verify_eval_against_spec(&eval_dag_input, &sum, &spec)?;
    let out_iv = sum.vals[eval_dag_input.nodes.len() - 1].clone();
    Ok(CheckedApproxSite {
        spec,
        carrier,
        dag: eval_dag_input,
        value_interval: out_iv,
        first_order_error: sum.first_order,
        remainder_error: sum.remainder,
        total_abs_error: sum.total_abs,
        total_rel_error: sum.total_rel,
        fixed_plan: None,
    })
}

fn validate_spec_budgets(spec: &ApproxSpec) -> Result<(), ErrorBoundRefusal> {
    if spec.abs_err.as_ref().is_some_and(|a| !a.is_positive()) {
        return Err(ErrorBoundRefusal::InvalidBudget {
            span: spec.span,
            detail: "`absErr` must be strictly positive".to_owned(),
        });
    }
    if spec.rel_err.as_ref().is_some_and(|r| !r.is_positive()) {
        return Err(ErrorBoundRefusal::InvalidBudget {
            span: spec.span,
            detail: "`relErr` must be strictly positive".to_owned(),
        });
    }
    Ok(())
}

fn verify_eval_against_spec(
    dag: &LoweredNumericDag,
    sum: &EvalSummary,
    spec: &ApproxSpec,
) -> Result<(), ErrorBoundRefusal> {
    if let Some(max_abs) = &spec.abs_err
        && sum.total_abs > *max_abs
    {
        return Err(ErrorBoundRefusal::BudgetExceeded {
            span: spec.span,
            proved: sum.total_abs.clone(),
            budget: max_abs.clone(),
            witness: worst_corner(dag, &sum.adjs),
        });
    }
    if let Some(max_rel) = &spec.rel_err {
        let Some(proved_rel) = &sum.total_rel else {
            return Err(ErrorBoundRefusal::Singularity {
                span: spec.span,
                op: "relErr",
                interval: sum.vals[dag.nodes.len() - 1].clone(),
            });
        };
        if proved_rel > max_rel {
            return Err(ErrorBoundRefusal::BudgetExceeded {
                span: spec.span,
                proved: proved_rel.clone(),
                budget: max_rel.clone(),
                witness: worst_corner(dag, &sum.adjs),
            });
        }
    }
    Ok(())
}

/// Verifies zero overflow and worst-case error `<= abs_err` for an explicit `Fixed(m, n)`.
pub fn verify_fixed_carrier(
    dag: &LoweredNumericDag,
    int_bits: u16,
    frac_bits: u16,
    signed: bool,
    abs_err: &Rat,
) -> Result<FixedAutoPlan, ErrorBoundRefusal> {
    if !abs_err.is_positive() {
        return Err(ErrorBoundRefusal::InvalidBudget {
            span: dag.span,
            detail: "`absErr` must be strictly positive".to_owned(),
        });
    }
    let val_c = container_for_total(int_bits.saturating_add(frac_bits)).ok_or_else(|| {
        ErrorBoundRefusal::FixedOverflow {
            span: dag.span,
            required_int_bits: int_bits,
            declared_int_bits: int_bits,
            witness: Vec::new(),
        }
    })?;
    let fc = NumericCarrier::Fixed {
        int_bits,
        frac_bits,
        signed,
    };
    let fixed_dag = rewrite_to_fixed(dag, fc);
    let sum = eval_dag(&fixed_dag)?;
    let mut req_ms: Vec<u16> = Vec::with_capacity(fixed_dag.nodes.len());
    let mut peak_accum = int_bits.saturating_add(frac_bits);

    for (idx, node) in fixed_dag.nodes.iter().enumerate() {
        let pert = iv_inflate(&sum.vals[idx], &sum.errs[idx]);
        let req_m = req_int_bits(&pert, frac_bits, signed).unwrap_or(int_bits);
        match node.op {
            LoweredOp::Mul(a, b) => {
                let pm = req_ms[a as usize].saturating_add(req_ms[b as usize]);
                peak_accum = peak_accum.max(pm.saturating_add(frac_bits.saturating_mul(2)));
            }
            LoweredOp::Fma(a, b, c) => {
                let pm = req_ms[a as usize]
                    .saturating_add(req_ms[b as usize])
                    .max(req_ms[c as usize])
                    .max(req_m)
                    .saturating_add(1);
                peak_accum = peak_accum.max(pm.saturating_add(frac_bits.saturating_mul(2)));
            }
            _ => {}
        }
        req_ms.push(req_m);
    }
    if sum.total_abs > *abs_err {
        return Err(ErrorBoundRefusal::BudgetExceeded {
            span: dag.span,
            proved: sum.total_abs,
            budget: abs_err.clone(),
            witness: worst_corner(&fixed_dag, &sum.adjs),
        });
    }
    let Some(acc_c) = container_for_total(peak_accum) else {
        return Err(ErrorBoundRefusal::FixedOverflow {
            span: dag.span,
            required_int_bits: peak_accum.saturating_sub(frac_bits.saturating_mul(2)),
            declared_int_bits: int_bits,
            witness: worst_corner(&fixed_dag, &sum.adjs),
        });
    };
    Ok(FixedAutoPlan {
        int_bits,
        frac_bits,
        signed,
        value_container: val_c,
        accumulator_container: acc_c,
        proved_error: sum.total_abs,
    })
}

/// Synthesizes a minimal overflow-free fixed-point plan meeting `abs_err`.
pub fn plan_fixed_auto(
    dag: &LoweredNumericDag,
    abs_err: &Rat,
    signed: bool,
) -> Result<FixedAutoPlan, ErrorBoundRefusal> {
    plan_fixed_auto_inner(dag, abs_err, None, signed)
}

fn plan_fixed_auto_inner(
    dag: &LoweredNumericDag,
    abs_err: &Rat,
    rel_err: Option<&Rat>,
    signed: bool,
) -> Result<FixedAutoPlan, ErrorBoundRefusal> {
    if !abs_err.is_positive() {
        return Err(ErrorBoundRefusal::InvalidBudget {
            span: dag.span,
            detail: "`absErr` must be strictly positive".to_owned(),
        });
    }
    let exact_dag = rewrite_carrier(dag, NumericCarrier::Exact);
    let base = eval_dag(&exact_dag)?;
    let out_iv = &base.vals[exact_dag.nodes.len() - 1];
    let effective_abs = if let Some(rel) = rel_err {
        let min_out = super::interval::iv_min_abs(out_iv);
        if !min_out.is_positive() {
            return Err(ErrorBoundRefusal::Singularity {
                span: dag.span,
                op: "relErr",
                interval: out_iv.clone(),
            });
        }
        let rel_abs = rel.mul(&min_out);
        if rel_abs < *abs_err {
            rel_abs
        } else {
            abs_err.clone()
        }
    } else {
        abs_err.clone()
    };
    let mut start_frac = 1u16;
    while start_frac < 60 && rat_inv_pow2(start_frac + 1) > effective_abs {
        start_frac += 1;
    }
    for frac_bits in start_frac..=60u16 {
        let pad = rat_inv_pow2(frac_bits);
        let mut max_m = if signed { 1u16 } else { 0u16 };
        let mut ok = true;
        for iv in &base.vals {
            let Some(m) = req_int_bits(&iv_inflate(iv, &pad), frac_bits, signed) else {
                ok = false;
                break;
            };
            max_m = max_m.max(m);
        }
        if !ok {
            continue;
        }
        for extra in 0u16..=2 {
            let int_bits = max_m.saturating_add(extra);
            if let Ok(plan) = verify_fixed_carrier(dag, int_bits, frac_bits, signed, &effective_abs)
            {
                return Ok(plan);
            }
        }
    }
    Err(ErrorBoundRefusal::FixedOverflow {
        span: dag.span,
        required_int_bits: 0,
        declared_int_bits: 0,
        witness: worst_corner(dag, &base.adjs),
    })
}

fn rewrite_to_fixed(dag: &LoweredNumericDag, fc: NumericCarrier) -> LoweredNumericDag {
    let target_frac = match fc {
        NumericCarrier::Fixed { frac_bits, .. } => frac_bits,
        _ => return rewrite_carrier(dag, fc),
    };
    let mut nodes = Vec::with_capacity(dag.nodes.len());
    let mut remap: Vec<u32> = Vec::with_capacity(dag.nodes.len());
    let mut zero_id: Option<u32> = None;

    for node in &dag.nodes {
        let mapped = remap_operands(&node.op, &remap);
        let on_target_grid = matches!(
            node.carrier,
            NumericCarrier::Fixed { frac_bits: g, .. } if g <= target_frac
        );
        if matches!(mapped, LoweredOp::Input { .. }) && !on_target_grid {
            let inp_id = u32::try_from(nodes.len()).unwrap_or(u32::MAX);
            nodes.push(super::LoweredNode {
                op: mapped,
                carrier: fc,
            });
            let zid = match zero_id {
                Some(z) => z,
                None => {
                    let z = u32::try_from(nodes.len()).unwrap_or(u32::MAX);
                    nodes.push(super::LoweredNode {
                        op: LoweredOp::Const(Rat::zero()),
                        carrier: fc,
                    });
                    zero_id = Some(z);
                    z
                }
            };
            let qid = u32::try_from(nodes.len()).unwrap_or(u32::MAX);
            nodes.push(super::LoweredNode {
                op: LoweredOp::Add(inp_id, zid),
                carrier: fc,
            });
            remap.push(qid);
        } else {
            let nid = u32::try_from(nodes.len()).unwrap_or(u32::MAX);
            nodes.push(super::LoweredNode {
                op: mapped,
                carrier: fc,
            });
            remap.push(nid);
        }
    }
    LoweredNumericDag {
        name: dag.name.clone(),
        span: dag.span,
        nodes,
    }
}

fn remap_operands(op: &LoweredOp, remap: &[u32]) -> LoweredOp {
    let m = |id: u32| remap.get(id as usize).copied().unwrap_or(id);
    match op {
        LoweredOp::Input { .. } | LoweredOp::Const(_) => op.clone(),
        LoweredOp::Neg(a) => LoweredOp::Neg(m(*a)),
        LoweredOp::Abs(a) => LoweredOp::Abs(m(*a)),
        LoweredOp::Add(a, b) => LoweredOp::Add(m(*a), m(*b)),
        LoweredOp::Sub(a, b) => LoweredOp::Sub(m(*a), m(*b)),
        LoweredOp::Mul(a, b) => LoweredOp::Mul(m(*a), m(*b)),
        LoweredOp::Div(a, b) => LoweredOp::Div(m(*a), m(*b)),
        LoweredOp::Fma(a, b, c) => LoweredOp::Fma(m(*a), m(*b), m(*c)),
        LoweredOp::Sqrt(a) => LoweredOp::Sqrt(m(*a)),
        LoweredOp::Exp(a) => LoweredOp::Exp(m(*a)),
        LoweredOp::Log(a) => LoweredOp::Log(m(*a)),
        LoweredOp::Sin(a) => LoweredOp::Sin(m(*a)),
        LoweredOp::Cos(a) => LoweredOp::Cos(m(*a)),
    }
}

fn rewrite_carrier(dag: &LoweredNumericDag, carrier: NumericCarrier) -> LoweredNumericDag {
    LoweredNumericDag {
        name: dag.name.clone(),
        span: dag.span,
        nodes: dag
            .nodes
            .iter()
            .map(|n| super::LoweredNode {
                op: n.op.clone(),
                carrier,
            })
            .collect(),
    }
}

pub(super) fn worst_corner(dag: &LoweredNumericDag, adjs: &[BoundInterval]) -> Vec<(String, Rat)> {
    let mut out = Vec::new();
    for (i, n) in dag.nodes.iter().enumerate() {
        if let LoweredOp::Input { name, domain, .. } = &n.op {
            let pick = if adjs.get(i).is_some_and(|a| a.hi.abs() >= a.lo.abs()) {
                domain.hi.clone()
            } else {
                domain.lo.clone()
            };
            out.push((name.clone(), pick));
        }
    }
    out
}
