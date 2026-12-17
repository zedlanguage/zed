//! `@approx` + `FPTaylor` error-bound attachment for fused quantized kernels.
//!
//! Builds the exact rounding DAG of one scale block of the fused kernel
//! (`acc_j = acc_{j-1} + (s * d_j) * x_j` in binary64, every `d_j` an exactly
//! representable decoded code) over sound input enclosures and verifies it
//! with the tiny-TCB first-order symbolic Taylor analyzer in `zed-verify`.

#![forbid(unsafe_code)]

use zed_num::{Int, Rat};
use zed_verify::{
    ErrorBudget, FpFormat, FpNode, FpOp, FpTaylorDag, RatInterval, verify_fptaylor_dag,
};
use zed_zir::ml_kernel::{QuantFormat, QuantKernelPlan};

use super::QuantFuseConfig;

/// Certified per-block absolute error bound of a fused quantized kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantErrorBound {
    /// Elements per analyzed block.
    pub block_len: u32,
    /// Proved worst-case absolute error of one block partial sum.
    pub abs_error: Rat,
    /// `true` iff `abs_error <= budget`.
    pub within_budget: bool,
}

/// Exact decoded-value enclosure of one code of `plan`'s format.
fn decode_range(plan: &QuantKernelPlan) -> Option<RatInterval> {
    let ints = RatInterval::from_i64_range;
    match plan.format {
        QuantFormat::Fp8E4M3 => ints(-448, 448),
        QuantFormat::MxFp4 | QuantFormat::NvFp4 => ints(-6, 6),
        QuantFormat::I2
        | QuantFormat::I4
        | QuantFormat::I8
        | QuantFormat::Q4K
        | QuantFormat::Q80 => {
            let c = plan.codec;
            if c.mask == 0 {
                ints(-128 - c.zero_point, 127 - c.zero_point)
            } else {
                ints(-c.zero_point, c.mask_i64() - c.zero_point)
            }
        }
    }
}

fn symmetric(bound: &Rat) -> Option<RatInterval> {
    let b = bound.abs();
    RatInterval::new(b.neg(), b)
}

/// Proves the per-block error bound of `plan` and compares it to `budget`.
///
/// Returns `None` when the analysis rejects the enclosure (e.g. overflow or zero block length).
#[must_use]
pub fn block_error_bound(
    plan: &QuantKernelPlan,
    config: &QuantFuseConfig,
    budget: &Rat,
) -> Option<QuantErrorBound> {
    let block_len = if plan.block == 0 {
        plan.lanes
    } else {
        plan.block
    };
    if block_len == 0 {
        return None;
    }
    let scale_dom = symmetric(&config.scale_bound)?;
    let dec_dom = decode_range(plan)?;
    let act_dom = symmetric(&config.activation_bound)?;
    let mut dag = FpTaylorDag::new();
    let mut next_input = 0u32;
    let mut input = |dag: &mut FpTaylorDag, domain: RatInterval| {
        let index = next_input;
        next_input += 1;
        dag.push(FpNode::new(FpOp::Input { index, domain }, FpFormat::F64))
    };
    let s = input(&mut dag, scale_dom);
    let mut acc: Option<u32> = None;
    for _ in 0..block_len {
        let d = input(&mut dag, dec_dom.clone());
        let x = input(&mut dag, act_dom.clone());
        let sd = dag.push(FpNode::new(FpOp::Mul(s, d), FpFormat::F64));
        let t = dag.push(FpNode::new(FpOp::Mul(sd, x), FpFormat::F64));
        acc = Some(match acc {
            None => t,
            Some(a) => dag.push(FpNode::new(FpOp::Add(a, t), FpFormat::F64)),
        });
    }
    let huge = Rat::from_int(Int::pow2(64));
    let report = verify_fptaylor_dag(&dag, &ErrorBudget::Abs(huge)).ok()?;
    let within_budget = report.total_abs_error <= *budget;
    Some(QuantErrorBound {
        block_len,
        abs_error: report.total_abs_error,
        within_budget,
    })
}
