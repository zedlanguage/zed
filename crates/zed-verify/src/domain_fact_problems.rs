//! Canonical [`LinearProblem`] builders and exact arbitrary-precision interval
//! arithmetic backing [`super::domain_fact`] binding verification.

use zed_num::Int;
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule, ZirType};

use crate::linear::{LinearIneq, LinearProblem, LinearTerm, VarDomain};

pub(crate) fn derived_arith_bounds(
    module: &ZirModule,
    op: PrimOp,
    inputs: &[ValueId],
) -> Option<(Int, Int)> {
    let (Some(a_lo), Some(a_hi)) = sound_int_bounds(module, *inputs.first()?)? else {
        return None;
    };
    match op {
        PrimOp::Neg => return Some((a_hi.neg(), a_lo.neg())),
        PrimOp::Abs => {
            return Some(if !a_lo.is_negative() {
                (a_lo, a_hi)
            } else if !a_hi.is_positive() {
                (a_hi.neg(), a_lo.neg())
            } else {
                (Int::zero(), a_lo.neg().max(a_hi))
            });
        }
        _ => {}
    }
    let (Some(b_lo), Some(b_hi)) = sound_int_bounds(module, *inputs.get(1)?)? else {
        return None;
    };
    match op {
        PrimOp::Add => Some((a_lo.add(&b_lo), a_hi.add(&b_hi))),
        PrimOp::Sub => Some((a_lo.sub(&b_hi), a_hi.sub(&b_lo))),
        PrimOp::Mul => {
            let c0 = a_lo.mul(&b_lo);
            let c1 = a_lo.mul(&b_hi);
            let c2 = a_hi.mul(&b_lo);
            let c3 = a_hi.mul(&b_hi);
            let lo = c0.clone().min(c1.clone()).min(c2.clone()).min(c3.clone());
            let hi = c0.max(c1).max(c2).max(c3);
            Some((lo, hi))
        }
        PrimOp::Div | PrimOp::Mod => {
            if !b_lo.is_positive() && !b_hi.is_negative() {
                return None;
            }
            if op == PrimOp::Mod {
                let bound = b_lo.abs().max(b_hi.abs()).sub(&Int::one());
                return Some((bound.neg(), bound));
            }
            let min_abs_b = b_lo.abs().min(b_hi.abs());
            let neg_endpoint = min_abs_b.sub(&Int::one()).sub(&a_lo);
            let q_max = a_hi
                .max(neg_endpoint)
                .div_floor(&min_abs_b)
                .ok()
                .unwrap_or(Int::zero());
            Some((q_max.neg(), q_max))
        }
        _ => None,
    }
}

fn single_var_ineq(var: u32, coeff: i64, bound: Int) -> LinearIneq {
    LinearIneq {
        terms: vec![LinearTerm {
            var,
            coeff: Int::from(coeff),
        }],
        bound,
    }
}

pub(crate) fn bounds_check_problem(lo: &Int, hi: &Int, len: &Int) -> LinearProblem {
    LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![
            single_var_ineq(0, 1, hi.clone()),
            single_var_ineq(0, -1, lo.neg()),
        ],
        goal: Some(single_var_ineq(0, 1, len.sub(&Int::one()))),
    }
}

pub(crate) fn slice_bounds_problem(
    s_lo: &Int,
    s_hi: &Int,
    e_lo: &Int,
    e_hi: &Int,
    len: &Int,
) -> LinearProblem {
    LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            single_var_ineq(0, 1, s_hi.clone()),
            single_var_ineq(0, -1, s_lo.neg()),
            single_var_ineq(1, 1, e_hi.clone()),
            single_var_ineq(1, -1, e_lo.neg()),
        ],
        goal: Some(single_var_ineq(1, 1, len.clone())),
    }
}

pub(crate) fn overflow_check_problem(
    out_lo: &Int,
    out_hi: &Int,
    check_upper: bool,
) -> LinearProblem {
    let goal = if check_upper {
        single_var_ineq(0, 1, Int::from(i64::MAX))
    } else {
        single_var_ineq(0, -1, Int::from(i64::MIN).neg())
    };
    LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![
            single_var_ineq(0, 1, out_hi.clone()),
            single_var_ineq(0, -1, out_lo.neg()),
        ],
        goal: Some(goal),
    }
}

fn cong_terms(modulus: &Int) -> (Vec<LinearTerm>, Vec<LinearTerm>) {
    let pos = vec![
        LinearTerm {
            var: 0,
            coeff: Int::one(),
        },
        LinearTerm {
            var: 1,
            coeff: modulus.neg(),
        },
    ];
    let neg = vec![
        LinearTerm {
            var: 0,
            coeff: Int::from(-1),
        },
        LinearTerm {
            var: 1,
            coeff: modulus.clone(),
        },
    ];
    (pos, neg)
}

pub(crate) fn congruence_mod_problem(rem: &Int, modulus: &Int) -> LinearProblem {
    let (pos, neg) = cong_terms(modulus);
    LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            LinearIneq {
                terms: pos.clone(),
                bound: rem.clone(),
            },
            LinearIneq {
                terms: neg,
                bound: rem.neg(),
            },
        ],
        goal: Some(LinearIneq {
            terms: pos,
            bound: rem.clone(),
        }),
    }
}

pub(crate) fn congruence_neq_problem(rem: &Int, modulus: &Int, c: &Int) -> LinearProblem {
    let (pos, neg) = cong_terms(modulus);
    LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            LinearIneq {
                terms: pos,
                bound: rem.clone(),
            },
            LinearIneq {
                terms: neg,
                bound: rem.neg(),
            },
            single_var_ineq(0, 1, c.clone()),
        ],
        goal: Some(single_var_ineq(0, 1, c.sub(&Int::one()))),
    }
}

pub(crate) fn producer_of(module: &ZirModule, vid: ValueId) -> Option<NodeId> {
    match module.values.get(vid)?.origin {
        ValueOrigin::NodeOutput { node, .. } => Some(node),
        ValueOrigin::RegionParam { .. } => None,
    }
}

pub(crate) fn literal_int(module: &ZirModule, vid: ValueId) -> Option<Int> {
    let prod = producer_of(module, vid)?;
    let Some(NodeKind::Const(cid)) = module.nodes.get(prod).map(|n| n.kind) else {
        return None;
    };
    match module.const_val(cid) {
        Some(ConstVal::Int(n)) => Some(n.clone()),
        _ => None,
    }
}

pub(crate) fn sound_coll_len(module: &ZirModule, coll: ValueId) -> Option<Int> {
    let prod = producer_of(module, coll)?;
    let kind = module.nodes.get(prod).map(|n| n.kind)?;
    let ins = module.node_inputs(prod).unwrap_or(&[]);
    match kind {
        NodeKind::Prim(PrimOp::ArrayMake | PrimOp::SeqMake) => Some(Int::from(ins.len() as i64)),
        NodeKind::Prim(PrimOp::RangeMake { inclusive }) if ins.len() == 2 => {
            let (lo, hi) = (literal_int(module, ins[0])?, literal_int(module, ins[1])?);
            lo.to_i64()?;
            hi.to_i64()?;
            let hi_excl = if inclusive { hi.add(&Int::one()) } else { hi };
            let diff = hi_excl.sub(&lo);
            Some(if diff.is_positive() {
                diff
            } else {
                Int::zero()
            })
        }
        _ => None,
    }
}

fn sound_literal_len_bounds(
    module: &ZirModule,
    op: PrimOp,
    coll: ValueId,
) -> Option<(Option<Int>, Option<Int>)> {
    let prod = producer_of(module, coll)?;
    let kind = module.nodes.get(prod).map(|n| n.kind)?;
    let ins = module.node_inputs(prod).unwrap_or(&[]);
    match (op, kind) {
        (PrimOp::ArrayLen, NodeKind::Prim(PrimOp::ArrayMake | PrimOp::SeqMake)) => {
            let n = Int::from(ins.len() as i64);
            Some((Some(n.clone()), Some(n)))
        }
        (PrimOp::RangeLen, NodeKind::Prim(PrimOp::RangeMake { .. })) => {
            let n = sound_coll_len(module, coll)?;
            Some((Some(n.clone()), Some(n)))
        }
        (PrimOp::MapLen, NodeKind::Prim(PrimOp::MapMake)) if ins.len().is_multiple_of(2) => {
            let pairs = ins.len() / 2;
            let lo = if pairs == 0 { Int::zero() } else { Int::one() };
            Some((Some(lo), Some(Int::from(pairs as i64))))
        }
        (PrimOp::SetLen, NodeKind::Prim(PrimOp::SetMake)) => {
            let lo = if ins.is_empty() {
                Int::zero()
            } else {
                Int::one()
            };
            Some((Some(lo), Some(Int::from(ins.len() as i64))))
        }
        _ => None,
    }
}

/// Derives sound `(lo, hi)` integer bounds for `vid`. Literal constants and
/// literal `ArrayLen`/`RangeLen`/`MapLen`/`SetLen` decide directly without
/// trusting `EdgeFact`.
pub fn sound_int_bounds(module: &ZirModule, vid: ValueId) -> Option<(Option<Int>, Option<Int>)> {
    if let Some(prod) = producer_of(module, vid)
        && let Some(node) = module.nodes.get(prod)
    {
        match node.kind {
            NodeKind::Const(cid) => {
                return match module.const_val(cid) {
                    Some(ConstVal::Int(n)) => Some((Some(n.clone()), Some(n.clone()))),
                    _ => None,
                };
            }
            NodeKind::Prim(
                op @ (PrimOp::ArrayLen | PrimOp::RangeLen | PrimOp::MapLen | PrimOp::SetLen),
            ) => {
                if let Some(&coll) = module.node_inputs(prod).and_then(|ins| ins.first())
                    && let Some(bounds) = sound_literal_len_bounds(module, op, coll)
                {
                    return Some(bounds);
                }
            }
            _ => {}
        }
    }
    let fact = module.edge_fact(vid)?;
    if fact.ty != ZirType::Int {
        return None;
    }
    let dom = fact.domain.as_ref()?;
    if dom.is_bottom {
        return None;
    }
    let iv = dom.interval.as_ref()?;
    if let (Some(lo), Some(hi)) = (&iv.lo, &iv.hi)
        && lo > hi
    {
        return None;
    }
    Some((iv.lo.clone(), iv.hi.clone()))
}

/// Returns a sound nonzero integer witness when `vid` is proved nonzero.
pub fn proved_nonzero_int_value(module: &ZirModule, vid: ValueId) -> Option<Int> {
    let (lo, hi) = sound_int_bounds(module, vid)?;
    if let Some(l) = lo
        && l.is_positive()
    {
        return Some(l);
    }
    if let Some(h) = hi
        && h.is_negative()
    {
        return Some(h);
    }
    None
}

/// Returns `true` iff `vid` is statically proved `>= 1`.
pub fn proved_positive_int_value(module: &ZirModule, vid: ValueId) -> bool {
    sound_int_bounds(module, vid).is_some_and(|(lo, _)| lo.is_some_and(|l| l >= Int::one()))
}
