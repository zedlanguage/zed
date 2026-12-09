//! Fixed-point `Fixed(m, n)` / `UFixed(m, n)` static zero-overflow,
//! intermediate widening, quantization error verification, and
//! `@approx(absErr: e, prefer: #fixed)` auto-integerization synthesis
//! (`design/04-05 §5`).

#![forbid(unsafe_code)]

use zed_num::{Int, Rat};

use super::cert::{FpTaylorCert, certify_fptaylor};
use super::interval::RatInterval;
use super::taylor::{analyze_fptaylor_dag, worst_case_corner};
use super::{
    ErrorBudget, FixedFormat, FpFormat, FpNode, FpOp, FpTaylorDag, FpTaylorError, rat_inv_pow2,
    rat_pow2,
};

/// Hardware integer accumulator container selected by auto-integerization.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntContainer {
    /// 16-bit integer container (`i16` / `u16`).
    I16,
    /// 32-bit integer container (`i32` / `u32`).
    I32,
    /// 64-bit integer container (`i64` / `u64`).
    I64,
    /// 128-bit integer container (`i128` / `u128`).
    I128,
}

impl IntContainer {
    /// Bit width of this container (`16`, `32`, `64`, or `128`).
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

/// Zero-allocation helper selecting the minimal integer container width (`16`/`32`/`64`/`128`)
/// that holds `fmt`, or `None` when `fmt` is invalid (`total_bits == 0` or `> 128`).
#[must_use]
pub const fn fixed_container_bits(fmt: FixedFormat) -> Option<IntContainer> {
    if !fmt.is_valid() {
        return None;
    }
    let tot = fmt.total_bits();
    if tot <= 16 {
        Some(IntContainer::I16)
    } else if tot <= 32 {
        Some(IntContainer::I32)
    } else if tot <= 64 {
        Some(IntContainer::I64)
    } else {
        Some(IntContainer::I128)
    }
}

/// Exact representable range of `fmt`:
/// - Signed `Fixed(m, n)`: `[-2^(m-1), 2^(m-1) - 2^-n]`
/// - Unsigned `UFixed(m, n)`: `[0, 2^m - 2^-n]`
#[must_use]
pub fn fixed_range(fmt: FixedFormat) -> Option<RatInterval> {
    if !fmt.is_valid() {
        return None;
    }
    let ulp = rat_inv_pow2(fmt.frac_bits);
    if fmt.signed {
        let lim = rat_pow2(fmt.int_bits - 1);
        RatInterval::new(lim.neg(), lim.sub(&ulp))
    } else {
        let lim = rat_pow2(fmt.int_bits);
        RatInterval::new(Rat::zero(), lim.sub(&ulp))
    }
}

/// Derives the minimum exact integer bits `m` so every value in `iv` fits in
/// `Fixed(m, frac_bits)` (signed) or `UFixed(m, frac_bits)` (unsigned).
///
/// Returns `None` when `signed == false` and `iv.lo < 0`, or when `m > 128`.
#[must_use]
pub fn required_int_bits(iv: &RatInterval, frac_bits: u16, signed: bool) -> Option<u16> {
    if !signed && iv.lo.is_negative() {
        return None;
    }
    let scale = rat_pow2(frac_bits);
    let q_lo = iv.lo.mul(&scale).floor();
    let q_hi = iv.hi.mul(&scale).ceil();
    let min_m = if signed { 1u16 } else { 0u16 };
    for m in min_m..=128u16 {
        let total = u32::from(m) + u32::from(frac_bits);
        if total == 0 || total > 128 {
            continue;
        }
        let (min_q, max_q) = if signed {
            let lim = Int::pow2(m - 1 + frac_bits);
            (lim.neg(), lim.sub(&Int::one()))
        } else {
            let lim = Int::pow2(m + frac_bits);
            (Int::zero(), lim.sub(&Int::one()))
        };
        if q_lo >= min_q && q_hi <= max_q {
            return Some(m);
        }
    }
    None
}

/// Per-node derived fixed-point format and intermediate product widening spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixedNodeSpec {
    /// Node index inside the verified DAG.
    pub node: u32,
    /// Minimum required integer bits `m_i` at this node.
    pub required_int_bits: u16,
    /// Widened intermediate product format `Q(m1+m2).(n1+n2)` when node is `Mul`/`Fma`.
    pub widened_product_fmt: Option<FixedFormat>,
    /// Perturbed value enclosure `[lo - e, hi + e]` proved within container bounds.
    pub perturbed_interval: RatInterval,
}

/// Complete fixed-point verification report proving zero overflow and error `<= abs_err`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixedVerifyReport {
    /// Target fixed-point container format.
    pub format: FixedFormat,
    /// Per-node integer-bit derivation and widening metadata.
    pub node_specs: Vec<FixedNodeSpec>,
    /// Maximum required integer bits across all nodes.
    pub peak_int_bits: u16,
    /// Proved total quantization error `<= abs_err`.
    pub total_error: Rat,
    /// Signed/unsigned hardware accumulator container holding the peak intermediate width.
    pub accumulator_container: IntContainer,
}

/// Auto-integerization synthesis output for `@approx(absErr: e, prefer: #fixed)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixedSynthesisPlan {
    /// Synthesized minimal fixed-point output format `Fixed(m, n)` / `UFixed(m, n)`.
    pub format: FixedFormat,
    /// Minimal integer container for the synthesized format (`i16`/`i32`/`i64`/`i128`).
    pub value_container: IntContainer,
    /// Minimal widening accumulator container holding intermediate products without overflow.
    pub accumulator_container: IntContainer,
    /// Proved total worst-case error (`<= requested abs_err`).
    pub proved_error: Rat,
    /// Independently replayable `FpTaylorCert` witnessing the synthesized plan.
    pub cert: FpTaylorCert,
}

/// Verifies zero overflow at every node and worst-case quantization error `<= abs_err`
/// for `dag` executing in `fmt`.
pub fn verify_fixed_dag(
    dag: &FpTaylorDag,
    fmt: FixedFormat,
    abs_err: &Rat,
) -> Result<FixedVerifyReport, FpTaylorError> {
    if fixed_range(fmt).is_none() {
        return Err(FpTaylorError::InvalidParameter {
            node: u32::MAX,
            reason: "invalid Fixed(m, n) bit widths",
        });
    }
    if !abs_err.is_positive() {
        return Err(FpTaylorError::InvalidParameter {
            node: u32::MAX,
            reason: "fixed-point absErr budget must be strictly positive",
        });
    }
    let fixed_dag = rewrite_dag_format(dag, FpFormat::Fixed(fmt));
    let report = analyze_fptaylor_dag(&fixed_dag)?;
    let (specs, peak_int_bits, peak_accum_bits) =
        collect_fixed_node_specs(&fixed_dag, fmt, &report);
    if report.total_abs_error > *abs_err {
        return Err(FpTaylorError::BudgetExceeded {
            proved: report.total_abs_error,
            budget: abs_err.clone(),
            witness: worst_case_corner(&fixed_dag, &report.node_adjoints),
        });
    }
    let Some(accum_container) = container_for_bits(peak_accum_bits) else {
        return Err(FpTaylorError::FixedOverflow {
            node: u32::try_from(fixed_dag.nodes.len().saturating_sub(1)).unwrap_or(0),
            required_int_bits: peak_accum_bits.saturating_sub(fmt.frac_bits.saturating_mul(2)),
            declared_int_bits: fmt.int_bits,
            interval: report.value_interval,
            witness: worst_case_corner(&fixed_dag, &report.node_adjoints),
        });
    };
    Ok(FixedVerifyReport {
        format: fmt,
        node_specs: specs,
        peak_int_bits,
        total_error: report.total_abs_error,
        accumulator_container: accum_container,
    })
}

fn collect_fixed_node_specs(
    fixed_dag: &FpTaylorDag,
    fmt: FixedFormat,
    report: &super::taylor::FpTaylorReport,
) -> (Vec<FixedNodeSpec>, u16, u16) {
    let mut specs: Vec<FixedNodeSpec> = Vec::with_capacity(fixed_dag.nodes.len());
    let mut peak_int_bits = if fmt.signed { 1u16 } else { 0u16 };
    let mut peak_accum_bits = fmt.total_bits();

    for (idx, node) in fixed_dag.nodes.iter().enumerate() {
        let id = u32::try_from(idx).unwrap_or(u32::MAX);
        let pert = report.node_intervals[idx]
            .inflate(report.node_error_radii[idx])
            .to_rat_interval();
        let req_m = required_int_bits(&pert, fmt.frac_bits, fmt.signed).unwrap_or(fmt.int_bits);
        peak_int_bits = peak_int_bits.max(req_m);
        let widened_product_fmt = match node.op {
            FpOp::Mul(a, b) => {
                let prod_fmt = FixedFormat {
                    int_bits: specs[a as usize]
                        .required_int_bits
                        .saturating_add(specs[b as usize].required_int_bits),
                    frac_bits: fmt.frac_bits.saturating_mul(2),
                    signed: fmt.signed,
                };
                peak_accum_bits = peak_accum_bits.max(prod_fmt.total_bits());
                Some(prod_fmt)
            }
            FpOp::Fma(a, b, c) => {
                let prod_int = specs[a as usize]
                    .required_int_bits
                    .saturating_add(specs[b as usize].required_int_bits);
                let accum_int = prod_int.max(specs[c as usize].required_int_bits).max(req_m);
                let prod_fmt = FixedFormat {
                    int_bits: accum_int,
                    frac_bits: fmt.frac_bits.saturating_mul(2),
                    signed: fmt.signed,
                };
                peak_accum_bits = peak_accum_bits.max(prod_fmt.total_bits());
                Some(prod_fmt)
            }
            _ => None,
        };
        specs.push(FixedNodeSpec {
            node: id,
            required_int_bits: req_m,
            widened_product_fmt,
            perturbed_interval: pert,
        });
    }
    (specs, peak_int_bits, peak_accum_bits)
}

/// Synthesizes a minimal provably overflow-free fixed-point plan and [`FpTaylorCert`]
/// satisfying `|f_fixed(x) - f(x)| <= abs_err` (`@approx(absErr: e, prefer: #fixed)`).
pub fn synthesize_fixed_plan(
    dag: &FpTaylorDag,
    abs_err: &Rat,
    signed: bool,
) -> Result<FixedSynthesisPlan, FpTaylorError> {
    if !abs_err.is_positive() {
        return Err(FpTaylorError::InvalidParameter {
            node: u32::MAX,
            reason: "absErr budget must be strictly positive",
        });
    }
    let exact_dag = rewrite_dag_format(dag, FpFormat::Exact);
    let base = analyze_fptaylor_dag(&exact_dag)?;
    let start_frac = min_frac_bits_for_budget(abs_err);
    for frac_bits in start_frac..=60u16 {
        let mut max_m = if signed { 1u16 } else { 0u16 };
        let mut feasible = true;
        let safety_pad = rat_inv_pow2(frac_bits);
        for iv in &base.node_intervals {
            let padded = iv.to_rat_interval().inflate(&safety_pad);
            let Some(m) = required_int_bits(&padded, frac_bits, signed) else {
                feasible = false;
                break;
            };
            max_m = max_m.max(m);
        }
        if !feasible {
            continue;
        }
        for extra_m in 0u16..=2 {
            let int_bits = max_m.saturating_add(extra_m);
            let fmt = FixedFormat {
                int_bits,
                frac_bits,
                signed,
            };
            let Some(val_container) = fixed_container_bits(fmt) else {
                continue;
            };
            if let Ok(rep) = verify_fixed_dag(dag, fmt, abs_err) {
                let fixed_dag = rewrite_dag_format(dag, FpFormat::Fixed(fmt));
                let cert = certify_fptaylor(&fixed_dag, ErrorBudget::Abs(abs_err.clone()))?;
                return Ok(FixedSynthesisPlan {
                    format: fmt,
                    value_container: val_container,
                    accumulator_container: rep.accumulator_container,
                    proved_error: rep.total_error,
                    cert,
                });
            }
        }
    }
    Err(FpTaylorError::FixedSynthesisFailed {
        budget: abs_err.clone(),
    })
}

fn rewrite_dag_format(dag: &FpTaylorDag, fmt: FpFormat) -> FpTaylorDag {
    let nodes = dag
        .nodes
        .iter()
        .map(|n| FpNode {
            op: n.op.clone(),
            format: fmt,
            extra_rel_err: n.extra_rel_err.clone(),
            extra_abs_err: n.extra_abs_err.clone(),
        })
        .collect();
    FpTaylorDag { nodes }
}

fn min_frac_bits_for_budget(abs_err: &Rat) -> u16 {
    let mut frac = 1u16;
    while frac < 60 && rat_inv_pow2(frac + 1) > *abs_err {
        frac += 1;
    }
    frac
}

const fn container_for_bits(bits: u16) -> Option<IntContainer> {
    if bits == 0 || bits > 128 {
        None
    } else if bits <= 16 {
        Some(IntContainer::I16)
    } else if bits <= 32 {
        Some(IntContainer::I32)
    } else if bits <= 64 {
        Some(IntContainer::I64)
    } else {
        Some(IntContainer::I128)
    }
}
