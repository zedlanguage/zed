//! Forward exact/perturbed step evaluation and reverse-mode VJP adjoint
//! backpropagation helpers for [`super::taylor`].

#![forbid(unsafe_code)]

use super::dyadic::Dyadic;
use super::dyadic_iv::DyadicInterval;
use super::{FpOp, FpTaylorError};

pub(super) fn eval_exact_node(
    id: u32,
    op: &FpOp,
    vals: &[DyadicInterval],
) -> Result<DyadicInterval, FpTaylorError> {
    Ok(match op {
        FpOp::Input { domain, .. } => DyadicInterval::from_rat_interval(domain),
        FpOp::Const(c) => DyadicInterval {
            lo: Dyadic::from_rat_lo(c),
            hi: Dyadic::from_rat_hi(c),
        },
        FpOp::Neg(a) => vals[*a as usize].neg(),
        FpOp::Abs(a) => vals[*a as usize].abs(),
        FpOp::Add(a, b) => vals[*a as usize].add(vals[*b as usize]),
        FpOp::Sub(a, b) => vals[*a as usize].sub(vals[*b as usize]),
        FpOp::Mul(a, b) => vals[*a as usize].mul(vals[*b as usize]),
        FpOp::Div(a, b) => vals[*a as usize].div(vals[*b as usize], id)?,
        FpOp::Fma(a, b, c) => vals[*a as usize].fma(vals[*b as usize], vals[*c as usize]),
        FpOp::Sqrt(a) => vals[*a as usize].sqrt(id)?,
        FpOp::Exp(a) => vals[*a as usize].exp(id)?,
        FpOp::Log(a) => vals[*a as usize].log(id)?,
        FpOp::Sin(a) => vals[*a as usize].sin(),
        FpOp::Cos(a) => vals[*a as usize].cos(),
    })
}

/// Returns `(delta_g, nl_rem)` bounding `|g(x~) - g(x)|` and its 2nd-order nonlinear remainder.
pub(super) fn eval_perturbed_step(
    id: u32,
    op: &FpOp,
    vals: &[DyadicInterval],
    errs: &[Dyadic],
    exact_iv: DyadicInterval,
) -> Result<(Dyadic, Dyadic), FpTaylorError> {
    Ok(match op {
        FpOp::Input { .. } | FpOp::Const(_) => (Dyadic::ZERO, Dyadic::ZERO),
        FpOp::Neg(a) | FpOp::Abs(a) => (errs[*a as usize], Dyadic::ZERO),
        FpOp::Add(a, b) | FpOp::Sub(a, b) => {
            (errs[*a as usize].add_hi(errs[*b as usize]), Dyadic::ZERO)
        }
        FpOp::Mul(a, b) => {
            let (ea, eb) = (errs[*a as usize], errs[*b as usize]);
            let nl = ea.mul_hi(eb);
            let lin = vals[*b as usize]
                .max_abs()
                .mul_hi(ea)
                .add_hi(vals[*a as usize].max_abs().mul_hi(eb));
            (lin.add_hi(nl), nl)
        }
        FpOp::Fma(a, b, c) => {
            let (ea, eb, ec) = (errs[*a as usize], errs[*b as usize], errs[*c as usize]);
            let nl = ea.mul_hi(eb);
            let lin = vals[*b as usize]
                .max_abs()
                .mul_hi(ea)
                .add_hi(vals[*a as usize].max_abs().mul_hi(eb))
                .add_hi(ec);
            (lin.add_hi(nl), nl)
        }
        FpOp::Div(a, b) => {
            let (ea, eb) = (errs[*a as usize], errs[*b as usize]);
            let pert_a = vals[*a as usize].inflate(ea);
            let pert_b = vals[*b as usize].inflate(eb);
            let inv_b = pert_b.recip(id)?;
            let inv_b2 = inv_b.mul(inv_b);
            let inv_b3 = inv_b2.mul(inv_b);
            let nl = inv_b2.max_abs().mul_hi(ea).mul_hi(eb).add_hi(
                pert_a
                    .max_abs()
                    .mul_hi(inv_b3.max_abs())
                    .mul_hi(eb)
                    .mul_hi(eb),
            );
            let lin = inv_b
                .max_abs()
                .mul_hi(ea)
                .add_hi(pert_a.max_abs().mul_hi(inv_b2.max_abs()).mul_hi(eb));
            (lin.add_hi(nl), nl)
        }
        FpOp::Sqrt(a) => return eval_pert_sqrt(id, *a, vals, errs),
        FpOp::Exp(a) => return eval_pert_exp(id, *a, vals, errs, exact_iv),
        FpOp::Log(a) => return eval_pert_log(id, *a, vals, errs),
        FpOp::Sin(a) | FpOp::Cos(a) => {
            let ea = errs[*a as usize];
            let nl = Dyadic::pow2(-1).mul_hi(ea).mul_hi(ea);
            (ea.add_hi(nl), nl)
        }
    })
}

fn eval_pert_sqrt(
    id: u32,
    a: u32,
    vals: &[DyadicInterval],
    errs: &[Dyadic],
) -> Result<(Dyadic, Dyadic), FpTaylorError> {
    let ea = errs[a as usize];
    let pert_a = vals[a as usize].inflate(ea);
    if !pert_a.lo.is_positive() {
        return Err(FpTaylorError::DerivativeSingularity {
            op: "sqrt",
            node: id,
            interval: pert_a.to_rat_interval(),
        });
    }
    let sq_lo = pert_a.sqrt(id)?.lo;
    let two_sq = sq_lo.mul_lo(Dyadic::pow2(1));
    let denom = pert_a.lo.mul_lo(sq_lo).mul_lo(Dyadic::pow2(3));
    if !two_sq.is_positive() || !denom.is_positive() {
        return Err(FpTaylorError::DerivativeSingularity {
            op: "sqrt",
            node: id,
            interval: pert_a.to_rat_interval(),
        });
    }
    let lin = ea.div_hi(two_sq);
    let nl = ea.mul_hi(ea).div_hi(denom);
    Ok((lin.add_hi(nl), nl))
}

fn eval_pert_exp(
    id: u32,
    a: u32,
    vals: &[DyadicInterval],
    errs: &[Dyadic],
    exact_iv: DyadicInterval,
) -> Result<(Dyadic, Dyadic), FpTaylorError> {
    let ea = errs[a as usize];
    let pert_a = vals[a as usize].inflate(ea);
    let exp_hi = pert_a.exp(id)?.hi;
    let nl = Dyadic::pow2(-1).mul_hi(exp_hi).mul_hi(ea).mul_hi(ea);
    let lin = exact_iv.hi.mul_hi(ea);
    Ok((lin.add_hi(nl), nl))
}

fn eval_pert_log(
    id: u32,
    a: u32,
    vals: &[DyadicInterval],
    errs: &[Dyadic],
) -> Result<(Dyadic, Dyadic), FpTaylorError> {
    let ea = errs[a as usize];
    let pert_a = vals[a as usize].inflate(ea);
    if !pert_a.lo.is_positive() {
        return Err(FpTaylorError::DomainViolation {
            op: "log",
            node: id,
            interval: pert_a.to_rat_interval(),
        });
    }
    let inv_lo = Dyadic::ONE.div_hi(pert_a.lo);
    let nl = Dyadic::pow2(-1)
        .mul_hi(inv_lo)
        .mul_hi(inv_lo)
        .mul_hi(ea)
        .mul_hi(ea);
    let lin = inv_lo.mul_hi(ea);
    Ok((lin.add_hi(nl), nl))
}

pub(super) fn backprop_adjoints(
    id: u32,
    op: &FpOp,
    vals: &[DyadicInterval],
    errs: &[Dyadic],
    adj: DyadicInterval,
    adjoints: &mut [DyadicInterval],
) -> Result<(), FpTaylorError> {
    let mut acc = |idx: u32, factor: DyadicInterval| {
        adjoints[idx as usize] = adjoints[idx as usize].add(adj.mul(factor));
    };
    match op {
        FpOp::Input { .. } | FpOp::Const(_) => {}
        FpOp::Neg(a) => acc(*a, DyadicInterval::NEG_ONE),
        FpOp::Abs(a) => {
            let pa = vals[*a as usize].inflate(errs[*a as usize]);
            let deriv = if !pa.lo.is_negative() {
                DyadicInterval::ONE
            } else if !pa.hi.is_positive() {
                DyadicInterval::NEG_ONE
            } else {
                DyadicInterval::UNIT
            };
            acc(*a, deriv);
        }
        FpOp::Add(a, b) => {
            acc(*a, DyadicInterval::ONE);
            acc(*b, DyadicInterval::ONE);
        }
        FpOp::Sub(a, b) => {
            acc(*a, DyadicInterval::ONE);
            acc(*b, DyadicInterval::NEG_ONE);
        }
        FpOp::Mul(a, b) => {
            acc(*a, vals[*b as usize]);
            acc(*b, vals[*a as usize]);
        }
        FpOp::Fma(a, b, c) => {
            acc(*a, vals[*b as usize]);
            acc(*b, vals[*a as usize]);
            acc(*c, DyadicInterval::ONE);
        }
        FpOp::Div(a, b) => {
            let inv_b = vals[*b as usize].recip(id)?;
            acc(*a, inv_b);
            acc(*b, vals[*a as usize].mul(inv_b).mul(inv_b).neg());
        }
        FpOp::Sqrt(a) => {
            let two = DyadicInterval {
                lo: Dyadic::pow2(1),
                hi: Dyadic::pow2(1),
            };
            acc(*a, vals[id as usize].mul(two).recip(id)?);
        }
        FpOp::Exp(a) => acc(*a, vals[id as usize]),
        FpOp::Log(a) => acc(*a, vals[*a as usize].recip(id)?),
        FpOp::Sin(a) => acc(*a, vals[*a as usize].cos()),
        FpOp::Cos(a) => acc(*a, vals[*a as usize].sin().neg()),
    }
    Ok(())
}
