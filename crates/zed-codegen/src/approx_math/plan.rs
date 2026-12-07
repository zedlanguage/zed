//! Fail-closed Remez polynomial degree selection, PWL LUT synthesis,
//! Newton–Raphson refinement planning, bilinear kernel admission, and exhaustive
//! 12-target capability checking (`R7-02b/approx-math`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;

use crate::strategy::{TargetKind, target_profile};

use super::coeffs::{PolyTier, poly_tiers};
use super::model::{ApproxMathError, ApproxMathOp, ApproxMathPlan};
use super::types::{
    APPROX_MATH_PLAN_DOMAIN, ApproxBudget, ApproxDomain, ApproxFloatKind, BilinearKernelKind,
    NewtonFuncKind, NewtonStrategy, RemezFuncKind, RemezSpec,
};

pub(crate) fn check_symbol(sym: &str) -> Result<(), ApproxMathError> {
    let bytes = sym.as_bytes();
    if bytes.is_empty() {
        return Err(ApproxMathError::InvalidSymbol {
            reason: "symbol must not be empty",
        });
    }
    if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_') {
        return Err(ApproxMathError::InvalidSymbol {
            reason: "symbol must start with ASCII letter or underscore",
        });
    }
    if !bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(ApproxMathError::InvalidSymbol {
            reason: "symbol must contain only ASCII alphanumeric or underscore",
        });
    }
    Ok(())
}

pub(crate) fn check_target_float_simd(
    target: TargetKind,
    float_kind: ApproxFloatKind,
    require_simd: bool,
) -> Result<(), ApproxMathError> {
    let profile = target_profile(target);
    if !profile.has_hw_fpu {
        return Err(ApproxMathError::TargetBlocker {
            target,
            feature: "hw_fpu",
            reason: "target lacks hardware FPU for float approximation lowering",
        });
    }
    if float_kind == ApproxFloatKind::F64 && !profile.supports_f64 {
        return Err(ApproxMathError::TargetBlocker {
            target,
            feature: "native_f64",
            reason: "target lacks native f64 hardware support",
        });
    }
    if require_simd && profile.simd_lane_bits == 0 {
        return Err(ApproxMathError::TargetBlocker {
            target,
            feature: "native_simd",
            reason: "target has simd_lane_bits == 0 for vectorized approx math",
        });
    }
    Ok(())
}

fn hash_op(h: &mut Hasher, op: &ApproxMathOp) {
    match op {
        ApproxMathOp::RemezPoly {
            func,
            float_kind,
            domain,
            elide_range_reduction,
            degree,
            coeffs_bits,
            scheme,
            ..
        } => {
            h.write_bytes(&[
                1,
                func.tag(),
                float_kind.tag(),
                u8::from(*elide_range_reduction),
                *degree,
                scheme.tag(),
            ]);
            h.write_u64(domain.lo.to_bits());
            h.write_u64(domain.hi.to_bits());
            h.write_u64(coeffs_bits.len() as u64);
            for &b in coeffs_bits {
                h.write_u64(b);
            }
        }
        ApproxMathOp::PwlLut {
            func,
            float_kind,
            domain,
            table,
            ..
        } => {
            h.write_bytes(&[2, func.tag(), float_kind.tag()]);
            h.write_u64(domain.lo.to_bits());
            h.write_u64(domain.hi.to_bits());
            h.write_u64(u64::from(table.segments));
        }
        ApproxMathOp::NewtonRefine {
            func,
            float_kind,
            strategy,
            ..
        } => {
            let (stag, iters) = match *strategy {
                NewtonStrategy::Refined { iterations } => (1u8, iterations),
                NewtonStrategy::ExactIeeeFallback => (2u8, 0),
            };
            h.write_bytes(&[3, func.tag(), float_kind.tag(), stag, iters]);
        }
        ApproxMathOp::Bilinear {
            kind,
            approx_opt_in,
        } => {
            h.write_bytes(&[4, kind.tag(), u8::from(*approx_opt_in)]);
        }
    }
}

pub(super) fn finish_plan(
    symbol: String,
    target: TargetKind,
    is_cryptosafe: bool,
    op: ApproxMathOp,
) -> ApproxMathPlan {
    let mut h = Hasher::with_domain(APPROX_MATH_PLAN_DOMAIN);
    h.write_str(&symbol);
    h.write_bytes(&[target.tag(), u8::from(is_cryptosafe)]);
    hash_op(&mut h, &op);
    ApproxMathPlan {
        symbol,
        target,
        op,
        is_cryptosafe,
        plan_digest: *h.finish().as_bytes(),
    }
}

fn wide_domain_errors(
    func: RemezFuncKind,
    float_kind: ApproxFloatKind,
    domain: ApproxDomain,
    tier: &PolyTier,
) -> (f64, f64) {
    let u = float_kind.unit_roundoff();
    let max_abs_x = domain.lo.abs().max(domain.hi.abs());
    match func {
        RemezFuncKind::Exp => {
            let rel = tier.primary_rel_err + 16.0 * u;
            let abs = if domain.hi <= 700.0 {
                rel * domain.hi.exp()
            } else {
                f64::INFINITY
            };
            (abs, rel)
        }
        RemezFuncKind::Sin | RemezFuncKind::Cos => {
            let limit = if float_kind == ApproxFloatKind::F64 {
                1.0e5
            } else {
                1.0e3
            };
            if max_abs_x > limit {
                return (f64::INFINITY, f64::INFINITY);
            }
            let cw_err = max_abs_x * 64.0 * u;
            let base = tier.primary_abs_err.max(1.2e-7);
            (base + cw_err, f64::INFINITY)
        }
        RemezFuncKind::Tanh => {
            let abs = tier.primary_abs_err + 16.0 * u;
            let rel = tier.primary_rel_err + 16.0 * u;
            (abs, rel)
        }
        RemezFuncKind::Sigmoid => {
            let abs = 2.0e-9 + 16.0 * u;
            let rel_ok = if float_kind == ApproxFloatKind::F64 {
                domain.lo >= -700.0
            } else {
                domain.lo >= -85.0
            };
            let rel = if rel_ok {
                2.0e-9 + 16.0 * u
            } else {
                f64::INFINITY
            };
            (abs, rel)
        }
        RemezFuncKind::Gelu => {
            let abs = 5.0e-4 + 16.0 * u;
            (abs, f64::INFINITY)
        }
    }
}

/// Selects the minimum-degree vectorized Remez minimax polynomial plan satisfying
/// `spec.budget` over `spec.domain`, eliding range reduction when `spec.domain`
/// lies inside the function's primary interval and failing closed on `@cryptosafe`,
/// `< u`, unsupported targets, or unsatisfiable budgets.
pub fn select_remez_plan(
    symbol: impl Into<String>,
    spec: RemezSpec,
    target: TargetKind,
    is_cryptosafe: bool,
) -> Result<ApproxMathPlan, ApproxMathError> {
    let symbol = symbol.into();
    check_symbol(&symbol)?;
    let _ = ApproxDomain::new(spec.domain.lo, spec.domain.hi)?;
    if is_cryptosafe {
        return Err(ApproxMathError::CryptosafeApproxForbidden);
    }
    spec.budget.validate(spec.float_kind)?;
    check_target_float_simd(target, spec.float_kind, true)?;

    let elide = spec.func.fits_primary_domain(spec.domain);
    let u = spec.float_kind.unit_roundoff();
    let mut best_proved = f64::INFINITY;
    for tier in poly_tiers(spec.func) {
        let (abs_err, rel_err) = if elide {
            (
                tier.primary_abs_err + 16.0 * u,
                tier.primary_rel_err + 16.0 * u,
            )
        } else {
            wide_domain_errors(spec.func, spec.float_kind, spec.domain, tier)
        };
        let metric = match spec.budget {
            ApproxBudget::Abs(_) => abs_err,
            ApproxBudget::Rel(_) => rel_err,
            ApproxBudget::Both { .. } => abs_err.max(rel_err),
        };
        if metric < best_proved {
            best_proved = metric;
        }
        if spec.budget.is_satisfied(abs_err, rel_err) {
            let coeffs_bits = tier.coeffs.iter().map(|c| c.to_bits()).collect();
            return Ok(finish_plan(
                symbol,
                target,
                is_cryptosafe,
                ApproxMathOp::RemezPoly {
                    func: spec.func,
                    float_kind: spec.float_kind,
                    domain: spec.domain,
                    elide_range_reduction: elide,
                    degree: tier.degree,
                    coeffs_bits,
                    scheme: spec.scheme,
                    proved_max_abs_err: abs_err,
                    proved_max_rel_err: rel_err,
                },
            ));
        }
    }
    Err(ApproxMathError::ErrorExceedsBudget {
        proved: best_proved,
    })
}

/// Selects the minimum Newton–Raphson refinement count (`0`, `1`, `2`, or exact
/// native IEEE `fdiv`/`sqrt` fallback) proving `rel_err <= budget`.
pub fn select_newton_plan(
    symbol: impl Into<String>,
    func: NewtonFuncKind,
    float_kind: ApproxFloatKind,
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

    let (Some(rel_limit), None) = (budget.rel_limit(), budget.abs_limit()) else {
        return Err(ApproxMathError::ErrorExceedsBudget {
            proved: f64::INFINITY,
        });
    };

    let u = float_kind.unit_roundoff();
    let tiers: [(u8, f64); 3] = match func {
        NewtonFuncKind::Rcp => [
            (0, 1.05e-2 + 8.0 * u),
            (1, 1.05e-4 + 8.0 * u),
            (2, 1.10e-8 + 16.0 * u),
        ],
        NewtonFuncKind::Rsqrt | NewtonFuncKind::Sqrt => [
            (0, 3.50e-2 + 8.0 * u),
            (1, 1.80e-3 + 8.0 * u),
            (2, 5.00e-6 + 16.0 * u),
        ],
    };

    let mut chosen = (NewtonStrategy::ExactIeeeFallback, u);
    for (iters, bound) in tiers {
        if bound <= rel_limit {
            chosen = (NewtonStrategy::Refined { iterations: iters }, bound);
            break;
        }
    }
    Ok(finish_plan(
        symbol,
        target,
        is_cryptosafe,
        ApproxMathOp::NewtonRefine {
            func,
            float_kind,
            strategy: chosen.0,
            proved_max_rel_err: chosen.1,
        },
    ))
}

/// Validates and constructs an [`ApproxMathPlan`] for a native Cranelift
/// bilinear kernel, refusing strict IEEE float Strassen unless `approx_opt_in`
/// is set and refusing `@cryptosafe` float shortcuts.
pub fn plan_bilinear_kernel(
    symbol: impl Into<String>,
    kind: BilinearKernelKind,
    target: TargetKind,
    approx_opt_in: bool,
    is_cryptosafe: bool,
) -> Result<ApproxMathPlan, ApproxMathError> {
    let symbol = symbol.into();
    check_symbol(&symbol)?;
    if let Some(float_kind) = kind.float_kind() {
        if is_cryptosafe {
            return Err(ApproxMathError::CryptosafeApproxForbidden);
        }
        if !approx_opt_in {
            return Err(ApproxMathError::StrictFloatBilinearForbidden { kind });
        }
        check_target_float_simd(target, float_kind, false)?;
    }
    Ok(finish_plan(
        symbol,
        target,
        is_cryptosafe,
        ApproxMathOp::Bilinear {
            kind,
            approx_opt_in,
        },
    ))
}
