//! Uniform power-of-two piecewise-linear (PWL) LUT synthesis with exact
//! Cody–Waite endpoint representation and range-reduction error bounds
//! (`R7-02b/approx-math`).

#![forbid(unsafe_code)]

use crate::strategy::TargetKind;

use super::model::{ApproxMathError, ApproxMathOp, ApproxMathPlan, PwlTable};
use super::plan::{check_symbol, check_target_float_simd, finish_plan};
use super::reference::eval_approx_func_exact;
use super::types::{ApproxBudget, ApproxDomain, ApproxFloatKind, RemezFuncKind};

fn first_deriv_bound(func: RemezFuncKind, domain: ApproxDomain) -> f64 {
    match func {
        RemezFuncKind::Exp => {
            if domain.hi <= 700.0 {
                domain.hi.exp()
            } else {
                f64::INFINITY
            }
        }
        RemezFuncKind::Sin | RemezFuncKind::Cos | RemezFuncKind::Tanh => 1.0,
        RemezFuncKind::Sigmoid => 0.25,
        RemezFuncKind::Gelu => 1.13,
    }
}

fn second_deriv_bound(func: RemezFuncKind, domain: ApproxDomain) -> f64 {
    match func {
        RemezFuncKind::Exp => {
            if domain.hi <= 700.0 {
                domain.hi.exp()
            } else {
                f64::INFINITY
            }
        }
        RemezFuncKind::Sin | RemezFuncKind::Cos => 1.0,
        RemezFuncKind::Tanh => 0.78,
        RemezFuncKind::Sigmoid => 0.10,
        RemezFuncKind::Gelu => 0.80,
    }
}

fn build_pwl_table(func: RemezFuncKind, domain: ApproxDomain, segments: u32) -> PwlTable {
    let width = domain.hi - domain.lo;
    let step = width / f64::from(segments);
    let inv_step = f64::from(segments) / width;
    let mut entries_f64 = Vec::with_capacity((segments as usize) * 2);
    let mut entries_f32 = Vec::with_capacity((segments as usize) * 2);
    for i in 0..segments {
        let x0 = domain.lo + f64::from(i) * step;
        let x1 = if i + 1 == segments {
            domain.hi
        } else {
            domain.lo + f64::from(i + 1) * step
        };
        let y0 = eval_approx_func_exact(func, x0);
        let dy = eval_approx_func_exact(func, x1) - y0;
        entries_f64.push(y0);
        entries_f64.push(dy);
        entries_f32.push(y0 as f32);
        entries_f32.push(dy as f32);
    }
    PwlTable {
        lo: domain.lo,
        hi: domain.hi,
        inv_step,
        segments,
        entries_f64,
        entries_f32,
    }
}

fn pwl_range_reduction_error(
    float_kind: ApproxFloatKind,
    domain: ApproxDomain,
    segments: u32,
    m1: f64,
) -> f64 {
    let width = domain.hi - domain.lo;
    let h = width / f64::from(segments);
    let inv_step = f64::from(segments) / width;
    let u = float_kind.unit_roundoff();
    let (lo_hi, lo_lo, lo_rem, inv_err) = match float_kind {
        ApproxFloatKind::F32 => {
            let hi = f64::from(domain.lo as f32);
            let lo = f64::from((domain.lo - hi) as f32);
            let rem = (domain.lo - hi - lo).abs();
            let ie = (inv_step - f64::from(inv_step as f32)).abs();
            (hi, lo, rem, ie)
        }
        ApproxFloatKind::F64 => (domain.lo, 0.0, 0.0, 0.0),
    };
    if !lo_hi.is_finite() || !lo_lo.is_finite() || !inv_step.is_finite() {
        return f64::INFINITY;
    }
    let same_sign_sterbenz = lo_hi != 0.0
        && lo_hi.signum() == domain.hi.signum()
        && lo_hi.abs() <= 2.0 * domain.hi.abs()
        && domain.hi.abs() <= 2.0 * lo_hi.abs();
    let x_sub_err = if same_sign_sterbenz {
        lo_rem + u * (width + lo_lo.abs())
    } else {
        let x_abs_max = domain.lo.abs().max(domain.hi.abs());
        lo_rem + u * (x_abs_max + lo_hi.abs() + width + lo_lo.abs())
    };
    let t_err_in_x = h * (width * inv_err + 2.0 * u * f64::from(segments));
    m1 * (x_sub_err + t_err_in_x) + 4.0 * u * h * m1
}

/// Synthesizes a uniform power-of-two piecewise-linear (PWL) LUT proving
/// `|f(x) - L_i(x)| <= (h^2 / 8) * M_2 + range_err + 8*u*M_0 <= abs_budget` (`4..=4096` segments).
pub fn synthesize_pwl_lut(
    symbol: impl Into<String>,
    func: RemezFuncKind,
    float_kind: ApproxFloatKind,
    domain: ApproxDomain,
    budget: ApproxBudget,
    target: TargetKind,
    is_cryptosafe: bool,
) -> Result<ApproxMathPlan, ApproxMathError> {
    let symbol = symbol.into();
    check_symbol(&symbol)?;
    if is_cryptosafe {
        return Err(ApproxMathError::CryptosafeApproxForbidden);
    }
    budget.validate(float_kind)?;
    check_target_float_simd(target, float_kind, true)?;
    let _ = ApproxDomain::new(domain.lo, domain.hi)?;
    if domain.hi <= domain.lo {
        return Err(ApproxMathError::InvalidDomain {
            lo: domain.lo,
            hi: domain.hi,
        });
    }
    let (Some(abs_limit), None) = (budget.abs_limit(), budget.rel_limit()) else {
        return Err(ApproxMathError::ErrorExceedsBudget {
            proved: f64::INFINITY,
        });
    };

    let m1 = first_deriv_bound(func, domain);
    let m2 = second_deriv_bound(func, domain);
    let m0 = eval_approx_func_exact(func, domain.lo)
        .abs()
        .max(eval_approx_func_exact(func, domain.hi).abs())
        .max(1.0);
    let u = float_kind.unit_roundoff();
    let width = domain.hi - domain.lo;
    let mut chosen: Option<(u32, f64)> = None;
    let mut best = f64::INFINITY;
    let mut seg = 4u32;
    while seg <= 4096 {
        let h = width / f64::from(seg);
        let range_err = pwl_range_reduction_error(float_kind, domain, seg, m1);
        let bound = 0.125 * h * h * m2 + range_err + 8.0 * u * m0;
        if bound < best {
            best = bound;
        }
        if bound <= abs_limit {
            chosen = Some((seg, bound));
            break;
        }
        seg <<= 1;
    }
    let Some((segments, proved_max_abs_err)) = chosen else {
        return Err(ApproxMathError::ErrorExceedsBudget { proved: best });
    };
    let table = build_pwl_table(func, domain, segments);
    Ok(finish_plan(
        symbol,
        target,
        is_cryptosafe,
        ApproxMathOp::PwlLut {
            func,
            float_kind,
            domain,
            table,
            proved_max_abs_err,
        },
    ))
}
