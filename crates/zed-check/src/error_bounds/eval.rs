//! Strictly iterative `O(V + E)` forward interval + reverse symbolic Taylor
//! evaluator for [`super::LoweredNumericDag`].

#![forbid(unsafe_code)]

use zed_num::{Int, Rat};
use zed_span::Span;

use super::elem::{iv_exp, iv_log, iv_sqrt, iv_trig};
use super::interval::{
    add_nonneg_up, fixed_bounds, iv_abs, iv_add, iv_inflate, iv_max_abs, iv_min_abs, iv_mul,
    iv_neg, iv_pt, iv_recip, iv_sub, mul_nonneg_up, req_int_bits, round_up,
};
use super::lower_util::is_exact_const_in_carrier;
use super::{
    BoundInterval, ErrorBoundRefusal, LoweredNode, LoweredNumericDag, LoweredOp, NumericCarrier,
    rat_inv_pow2,
};

pub(super) struct EvalSummary {
    pub(super) vals: Vec<BoundInterval>,
    pub(super) errs: Vec<Rat>,
    pub(super) adjs: Vec<BoundInterval>,
    pub(super) first_order: Rat,
    pub(super) remainder: Rat,
    pub(super) total_abs: Rat,
    pub(super) total_rel: Option<Rat>,
}

pub(super) fn eval_dag(dag: &LoweredNumericDag) -> Result<EvalSummary, ErrorBoundRefusal> {
    let n = dag.nodes.len();
    if n == 0 {
        return Err(ErrorBoundRefusal::UnsupportedExpr {
            span: dag.span,
            detail: "`@approx` DAG is empty".to_owned(),
        });
    }
    let mut vals = Vec::with_capacity(n);
    let mut errs = Vec::with_capacity(n);
    let mut rems = Vec::with_capacity(n);
    let mut ers = Vec::with_capacity(n);
    let mut eas = Vec::with_capacity(n);

    for (idx, node) in dag.nodes.iter().enumerate() {
        validate_lowered_node(idx, node, dag.span)?;
        let exact_op = match &node.op {
            LoweredOp::Input { .. } | LoweredOp::Neg(_) | LoweredOp::Abs(_) => true,
            LoweredOp::Const(c) => is_exact_const_in_carrier(c, node.carrier),
            _ => false,
        };
        let (er, ea) = if exact_op {
            (Rat::zero(), Rat::zero())
        } else {
            (node.carrier.unit_roundoff(), node.carrier.abs_floor())
        };
        let iv = eval_iv(&node.op, &vals, dag.span)?;
        let (dg, nl) = eval_pert(&node.op, &vals, &errs, &iv, dag.span)?;
        let pert_mag = add_nonneg_up(&iv_max_abs(&iv), &dg);
        let err = add_nonneg_up(&add_nonneg_up(&dg, &mul_nonneg_up(&pert_mag, &er)), &ea);
        let rho = add_nonneg_up(&nl, &mul_nonneg_up(&dg, &er));
        vals.push(iv);
        errs.push(err);
        rems.push(rho);
        ers.push(er);
        eas.push(ea);
    }

    let mut adjs = vec![iv_pt(Rat::zero()); n];
    adjs[n - 1] = iv_pt(Rat::one());
    let mut e1 = Rat::zero();
    let mut r2 = Rat::zero();
    for i in (0..n).rev() {
        let adj = adjs[i].clone();
        let sr = iv_max_abs(&iv_mul(&adj, &vals[i]));
        let sa = iv_max_abs(&adj);
        let t1 = add_nonneg_up(&mul_nonneg_up(&sr, &ers[i]), &mul_nonneg_up(&sa, &eas[i]));
        e1 = add_nonneg_up(&e1, &t1);
        r2 = add_nonneg_up(&r2, &mul_nonneg_up(&sa, &rems[i]));
        backprop(&dag.nodes[i].op, i, &vals, &errs, &adj, &mut adjs, dag.span)?;
    }
    check_fixed_node_bounds(dag, &vals, &errs, &adjs)?;
    check_ieee_node_bounds(dag, &vals, &errs)?;
    let total_abs = round_up(&e1.add(&r2));
    let min_out = iv_min_abs(&vals[n - 1]);
    let total_rel = if min_out.is_positive() {
        total_abs.div(&min_out).ok().map(|r| round_up(&r))
    } else {
        None
    };
    Ok(EvalSummary {
        vals,
        errs,
        adjs,
        first_order: e1,
        remainder: r2,
        total_abs,
        total_rel,
    })
}

fn eval_iv(
    op: &LoweredOp,
    vals: &[BoundInterval],
    span: Span,
) -> Result<BoundInterval, ErrorBoundRefusal> {
    Ok(match op {
        LoweredOp::Input { domain, .. } => domain.clone(),
        LoweredOp::Const(c) => iv_pt(c.clone()),
        LoweredOp::Neg(a) => iv_neg(&vals[*a as usize]),
        LoweredOp::Abs(a) => iv_abs(&vals[*a as usize]),
        LoweredOp::Add(a, b) => iv_add(&vals[*a as usize], &vals[*b as usize]),
        LoweredOp::Sub(a, b) => iv_sub(&vals[*a as usize], &vals[*b as usize]),
        LoweredOp::Mul(a, b) => iv_mul(&vals[*a as usize], &vals[*b as usize]),
        LoweredOp::Div(a, b) => iv_mul(&vals[*a as usize], &iv_recip(&vals[*b as usize], span)?),
        LoweredOp::Fma(a, b, c) => iv_add(
            &iv_mul(&vals[*a as usize], &vals[*b as usize]),
            &vals[*c as usize],
        ),
        LoweredOp::Sqrt(a) => iv_sqrt(&vals[*a as usize], span)?,
        LoweredOp::Exp(a) => iv_exp(&vals[*a as usize], span)?,
        LoweredOp::Log(a) => iv_log(&vals[*a as usize], span)?,
        LoweredOp::Sin(a) => iv_trig(&vals[*a as usize], true),
        LoweredOp::Cos(a) => iv_trig(&vals[*a as usize], false),
    })
}

fn eval_pert(
    op: &LoweredOp,
    vals: &[BoundInterval],
    errs: &[Rat],
    iv: &BoundInterval,
    span: Span,
) -> Result<(Rat, Rat), ErrorBoundRefusal> {
    Ok(match op {
        LoweredOp::Input { .. } | LoweredOp::Const(_) => (Rat::zero(), Rat::zero()),
        LoweredOp::Neg(a) | LoweredOp::Abs(a) => (errs[*a as usize].clone(), Rat::zero()),
        LoweredOp::Add(a, b) | LoweredOp::Sub(a, b) => (
            round_up(&errs[*a as usize].add(&errs[*b as usize])),
            Rat::zero(),
        ),
        LoweredOp::Mul(a, b) => {
            let (ea, eb) = (&errs[*a as usize], &errs[*b as usize]);
            let nl = round_up(&ea.mul(eb));
            let lin = iv_max_abs(&vals[*b as usize])
                .mul(ea)
                .add(&iv_max_abs(&vals[*a as usize]).mul(eb));
            (round_up(&lin.add(&nl)), nl)
        }
        LoweredOp::Fma(a, b, c) => {
            let (ea, eb, ec) = (&errs[*a as usize], &errs[*b as usize], &errs[*c as usize]);
            let nl = round_up(&ea.mul(eb));
            let lin = iv_max_abs(&vals[*b as usize])
                .mul(ea)
                .add(&iv_max_abs(&vals[*a as usize]).mul(eb))
                .add(ec);
            (round_up(&lin.add(&nl)), nl)
        }
        LoweredOp::Div(a, b) => {
            let (ea, eb) = (&errs[*a as usize], &errs[*b as usize]);
            let pa = iv_inflate(&vals[*a as usize], ea);
            let pb = iv_inflate(&vals[*b as usize], eb);
            let inv = iv_recip(&pb, span)?;
            let inv2 = iv_mul(&inv, &inv);
            let inv3 = iv_mul(&inv2, &inv);
            let nl = round_up(
                &iv_max_abs(&inv2)
                    .mul(ea)
                    .mul(eb)
                    .add(&iv_max_abs(&pa).mul(&iv_max_abs(&inv3)).mul(eb).mul(eb)),
            );
            let lin = iv_max_abs(&inv)
                .mul(ea)
                .add(&iv_max_abs(&pa).mul(&iv_max_abs(&inv2)).mul(eb));
            (round_up(&lin.add(&nl)), nl)
        }
        LoweredOp::Sqrt(a) => return eval_pert_sqrt(*a, vals, errs, span),
        LoweredOp::Exp(a) => return eval_pert_exp(*a, vals, errs, iv, span),
        LoweredOp::Log(a) => return eval_pert_log(*a, vals, errs, span),
        LoweredOp::Sin(a) | LoweredOp::Cos(a) => {
            let ea = &errs[*a as usize];
            let nl = round_up(&rat_inv_pow2(1).mul(ea).mul(ea));
            (round_up(&ea.add(&nl)), nl)
        }
    })
}

fn eval_pert_sqrt(
    a: u32,
    vals: &[BoundInterval],
    errs: &[Rat],
    span: Span,
) -> Result<(Rat, Rat), ErrorBoundRefusal> {
    let ea = &errs[a as usize];
    let pa = iv_inflate(&vals[a as usize], ea);
    if !pa.lo.is_positive() {
        return Err(ErrorBoundRefusal::Singularity {
            span,
            op: "sqrt",
            interval: pa,
        });
    }
    let s = iv_sqrt(&pa, span)?.lo;
    let two_s = s.mul(&Rat::from_int(Int::from(2)));
    let denom = pa.lo.mul(&s).mul(&Rat::from_int(Int::from(8)));
    if !two_s.is_positive() || !denom.is_positive() {
        return Err(ErrorBoundRefusal::Singularity {
            span,
            op: "sqrt",
            interval: pa,
        });
    }
    let lin = ea.div(&two_s).unwrap_or_default();
    let nl = round_up(&ea.mul(ea).div(&denom).unwrap_or_default());
    Ok((round_up(&lin.add(&nl)), nl))
}

fn validate_lowered_node(
    idx: usize,
    node: &LoweredNode,
    span: Span,
) -> Result<(), ErrorBoundRefusal> {
    if let NumericCarrier::Fixed {
        int_bits,
        frac_bits,
        signed,
    } = node.carrier
    {
        let tot = u32::from(int_bits) + u32::from(frac_bits);
        if (signed && int_bits == 0) || tot == 0 || tot > 128 {
            return Err(ErrorBoundRefusal::FixedOverflow {
                span,
                required_int_bits: int_bits,
                declared_int_bits: int_bits,
                witness: Vec::new(),
            });
        }
    }
    let check = |op: u32| {
        if (op as usize) >= idx {
            Err(ErrorBoundRefusal::UnsupportedExpr {
                span,
                detail: format!("out-of-order operand {op} at DAG node {idx}"),
            })
        } else {
            Ok(())
        }
    };
    match &node.op {
        LoweredOp::Input { domain, .. } => {
            if domain.lo > domain.hi {
                return Err(ErrorBoundRefusal::UnsupportedExpr {
                    span,
                    detail: "invalid input interval with lo > hi".to_owned(),
                });
            }
            Ok(())
        }
        LoweredOp::Const(_) => Ok(()),
        LoweredOp::Neg(a)
        | LoweredOp::Abs(a)
        | LoweredOp::Sqrt(a)
        | LoweredOp::Exp(a)
        | LoweredOp::Log(a)
        | LoweredOp::Sin(a)
        | LoweredOp::Cos(a) => check(*a),
        LoweredOp::Add(a, b)
        | LoweredOp::Sub(a, b)
        | LoweredOp::Mul(a, b)
        | LoweredOp::Div(a, b) => {
            check(*a)?;
            check(*b)
        }
        LoweredOp::Fma(a, b, c) => {
            check(*a)?;
            check(*b)?;
            check(*c)
        }
    }
}

fn check_fixed_node_bounds(
    dag: &LoweredNumericDag,
    vals: &[BoundInterval],
    errs: &[Rat],
    adjs: &[BoundInterval],
) -> Result<(), ErrorBoundRefusal> {
    for (idx, node) in dag.nodes.iter().enumerate() {
        let NumericCarrier::Fixed {
            int_bits,
            frac_bits,
            signed,
        } = node.carrier
        else {
            continue;
        };
        let (r_lo, r_hi) = fixed_bounds(int_bits, frac_bits, signed);
        let pert = iv_inflate(&vals[idx], &errs[idx]);
        if pert.lo < r_lo || pert.hi > r_hi {
            let req_m = req_int_bits(&pert, frac_bits, signed).unwrap_or(u16::MAX);
            return Err(ErrorBoundRefusal::FixedOverflow {
                span: dag.span,
                required_int_bits: req_m,
                declared_int_bits: int_bits,
                witness: super::plan::worst_corner(dag, adjs),
            });
        }
    }
    Ok(())
}

fn check_ieee_node_bounds(
    dag: &LoweredNumericDag,
    vals: &[BoundInterval],
    errs: &[Rat],
) -> Result<(), ErrorBoundRefusal> {
    let mut limits: [Option<Rat>; 4] = [None, None, None, None];
    for (idx, node) in dag.nodes.iter().enumerate() {
        let ext_limit;
        let limit = match node.carrier {
            NumericCarrier::F16
            | NumericCarrier::Bf16
            | NumericCarrier::F32
            | NumericCarrier::F64 => {
                let slot = match node.carrier {
                    NumericCarrier::F16 => 0usize,
                    NumericCarrier::Bf16 => 1,
                    NumericCarrier::F32 => 2,
                    _ => 3,
                };
                if limits[slot].is_none() {
                    limits[slot] = node.carrier.max_finite();
                }
                match &limits[slot] {
                    Some(v) => v,
                    None => continue,
                }
            }
            NumericCarrier::ExtFloat(fmt) => {
                ext_limit = fmt.max_finite_rat();
                &ext_limit
            }
            NumericCarrier::Exact | NumericCarrier::Fixed { .. } => continue,
        };
        let pert = iv_inflate(&vals[idx], &errs[idx]);
        if iv_max_abs(&pert) > *limit {
            return Err(ErrorBoundRefusal::Singularity {
                span: dag.span,
                op: "overflow",
                interval: pert,
            });
        }
    }
    Ok(())
}

fn eval_pert_exp(
    a: u32,
    vals: &[BoundInterval],
    errs: &[Rat],
    iv: &BoundInterval,
    span: Span,
) -> Result<(Rat, Rat), ErrorBoundRefusal> {
    let ea = &errs[a as usize];
    let eh = iv_exp(&iv_inflate(&vals[a as usize], ea), span)?.hi;
    let nl = round_up(&rat_inv_pow2(1).mul(&eh).mul(ea).mul(ea));
    Ok((round_up(&iv.hi.mul(ea).add(&nl)), nl))
}

fn eval_pert_log(
    a: u32,
    vals: &[BoundInterval],
    errs: &[Rat],
    span: Span,
) -> Result<(Rat, Rat), ErrorBoundRefusal> {
    let ea = &errs[a as usize];
    let pa = iv_inflate(&vals[a as usize], ea);
    if !pa.lo.is_positive() {
        return Err(ErrorBoundRefusal::Singularity {
            span,
            op: "log",
            interval: pa,
        });
    }
    let inv = pa.lo.recip().unwrap_or_default();
    let nl = round_up(&rat_inv_pow2(1).mul(&inv).mul(&inv).mul(ea).mul(ea));
    Ok((round_up(&inv.mul(ea).add(&nl)), nl))
}

fn backprop(
    op: &LoweredOp,
    idx: usize,
    vals: &[BoundInterval],
    errs: &[Rat],
    adj: &BoundInterval,
    adjs: &mut [BoundInterval],
    span: Span,
) -> Result<(), ErrorBoundRefusal> {
    let mut acc = |k: u32, f: &BoundInterval| {
        adjs[k as usize] = iv_add(&adjs[k as usize], &iv_mul(adj, f));
    };
    let one = iv_pt(Rat::one());
    let neg_one = iv_pt(Rat::from_int(Int::from(-1)));
    let unit = BoundInterval {
        lo: Rat::from_int(Int::from(-1)),
        hi: Rat::one(),
    };
    match op {
        LoweredOp::Input { .. } | LoweredOp::Const(_) => {}
        LoweredOp::Neg(a) => acc(*a, &neg_one),
        LoweredOp::Abs(a) => {
            let pa = iv_inflate(&vals[*a as usize], &errs[*a as usize]);
            let d = if !pa.lo.is_negative() {
                &one
            } else if !pa.hi.is_positive() {
                &neg_one
            } else {
                &unit
            };
            acc(*a, d);
        }
        LoweredOp::Add(a, b) => {
            acc(*a, &one);
            acc(*b, &one);
        }
        LoweredOp::Sub(a, b) => {
            acc(*a, &one);
            acc(*b, &neg_one);
        }
        LoweredOp::Mul(a, b) => {
            acc(*a, &vals[*b as usize]);
            acc(*b, &vals[*a as usize]);
        }
        LoweredOp::Fma(a, b, c) => {
            acc(*a, &vals[*b as usize]);
            acc(*b, &vals[*a as usize]);
            acc(*c, &one);
        }
        LoweredOp::Div(a, b) => {
            let inv = iv_recip(&vals[*b as usize], span)?;
            acc(*a, &inv);
            acc(
                *b,
                &iv_neg(&iv_mul(&vals[*a as usize], &iv_mul(&inv, &inv))),
            );
        }
        LoweredOp::Sqrt(a) => {
            if !vals[*a as usize].lo.is_positive() {
                return Err(ErrorBoundRefusal::Singularity {
                    span,
                    op: "sqrt",
                    interval: vals[*a as usize].clone(),
                });
            }
            let denom = iv_mul(&vals[idx], &iv_pt(Rat::from_int(Int::from(2))));
            acc(*a, &iv_recip(&denom, span)?);
        }
        LoweredOp::Exp(a) => acc(*a, &vals[idx]),
        LoweredOp::Log(a) => acc(*a, &iv_recip(&vals[*a as usize], span)?),
        LoweredOp::Sin(a) => acc(*a, &iv_trig(&vals[*a as usize], false)),
        LoweredOp::Cos(a) => acc(*a, &iv_neg(&iv_trig(&vals[*a as usize], true))),
    }
    Ok(())
}
