//! Lower checked numeric DAGs and budgets into the independent verifier.
#![forbid(unsafe_code)]

use zed_check::error_bounds::{ApproxSpec, LoweredNumericDag, LoweredOp, NumericCarrier};
use zed_verify::{ErrorBudget, FixedFormat, FpFormat, FpNode, FpOp, FpTaylorDag, RatInterval};

fn to_fp_format(c: NumericCarrier) -> FpFormat {
    match c {
        NumericCarrier::Exact => FpFormat::Exact,
        NumericCarrier::F16 => FpFormat::F16,
        NumericCarrier::Bf16 => FpFormat::Bf16,
        NumericCarrier::F32 => FpFormat::F32,
        NumericCarrier::F64 => FpFormat::F64,
        NumericCarrier::ExtFloat(ext) => FpFormat::ExtFloat(ext),
        NumericCarrier::Fixed {
            int_bits,
            frac_bits,
            signed,
        } => FpFormat::Fixed(FixedFormat {
            int_bits,
            frac_bits,
            signed,
        }),
    }
}

pub(super) fn lowered_to_fptaylor(dag: &LoweredNumericDag) -> FpTaylorDag {
    let nodes = dag
        .nodes
        .iter()
        .map(|n| {
            let op = match &n.op {
                LoweredOp::Input { index, domain, .. } => FpOp::Input {
                    index: *index,
                    domain: RatInterval {
                        lo: domain.lo.clone(),
                        hi: domain.hi.clone(),
                    },
                },
                LoweredOp::Const(c) => FpOp::Const(c.clone()),
                LoweredOp::Neg(a) => FpOp::Neg(*a),
                LoweredOp::Abs(a) => FpOp::Abs(*a),
                LoweredOp::Add(a, b) => FpOp::Add(*a, *b),
                LoweredOp::Sub(a, b) => FpOp::Sub(*a, *b),
                LoweredOp::Mul(a, b) => FpOp::Mul(*a, *b),
                LoweredOp::Div(a, b) => FpOp::Div(*a, *b),
                LoweredOp::Fma(a, b, c) => FpOp::Fma(*a, *b, *c),
                LoweredOp::Sqrt(a) => FpOp::Sqrt(*a),
                LoweredOp::Exp(a) => FpOp::Exp(*a),
                LoweredOp::Log(a) => FpOp::Log(*a),
                LoweredOp::Sin(a) => FpOp::Sin(*a),
                LoweredOp::Cos(a) => FpOp::Cos(*a),
            };
            FpNode::new(op, to_fp_format(n.carrier))
        })
        .collect();
    FpTaylorDag { nodes }
}

pub(super) fn spec_to_budget(spec: &ApproxSpec) -> anyhow::Result<ErrorBudget> {
    match (&spec.abs_err, &spec.rel_err) {
        (Some(abs), Some(rel)) => Ok(ErrorBudget::Both {
            abs: abs.clone(),
            rel: rel.clone(),
        }),
        (Some(abs), None) => Ok(ErrorBudget::Abs(abs.clone())),
        (None, Some(rel)) => Ok(ErrorBudget::Rel(rel.clone())),
        (None, None) => anyhow::bail!("missing source error budget"),
    }
}

#[cfg(test)]
#[path = "../../tests/support/numeric_bridge.rs"]
mod tests;
