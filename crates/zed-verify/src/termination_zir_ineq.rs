//! Affine value modeling and linear inequality extraction for ZIR-bound
//! termination verification.

use zed_hash::FastHashMap;
use zed_num::Int;
use zed_zir::{PrimOp, ValueId, ZirModule};

use crate::linear::{LinearIneq, LinearTerm};

#[derive(Clone, Debug)]
pub(super) enum ValModel {
    Affine(FastHashMap<u32, Int>, Int),
    DivParam { param: u32, divisor: i64 },
    Param(u32),
    SubtermOf(u32),
}

pub(super) fn eval_prim_model(
    op: PrimOp,
    inputs: &[ValueId],
    models: &FastHashMap<ValueId, ValModel>,
) -> Option<ValModel> {
    match op {
        PrimOp::Add | PrimOp::Sub if inputs.len() == 2 => {
            let (mut lm, lc) = to_affine(models.get(&inputs[0])?)?;
            let (rm, rc) = to_affine(models.get(&inputs[1])?)?;
            let sub = matches!(op, PrimOp::Sub);
            for (k, v) in rm {
                let d = if sub { v.neg() } else { v };
                let next = lm.get(&k).map_or_else(|| d.clone(), |old| old.add(&d));
                if next.is_zero() {
                    lm.remove(&k);
                } else {
                    lm.insert(k, next);
                }
            }
            let c = if sub { lc.sub(&rc) } else { lc.add(&rc) };
            Some(ValModel::Affine(lm, c))
        }
        PrimOp::Div if inputs.len() == 2 => {
            let ValModel::Param(param) = models.get(&inputs[0])? else {
                return None;
            };
            let (rm, rc) = to_affine(models.get(&inputs[1])?)?;
            let d = rm.is_empty().then(|| rc.as_small())??;
            (d >= 2).then_some(ValModel::DivParam {
                param: *param,
                divisor: d,
            })
        }
        PrimOp::AtomPayload | PrimOp::TupleGet(_) | PrimOp::RecordGet(_) => {
            match models.get(inputs.first()?)? {
                ValModel::Param(p) | ValModel::SubtermOf(p) => Some(ValModel::SubtermOf(*p)),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn to_affine(m: &ValModel) -> Option<(FastHashMap<u32, Int>, Int)> {
    match m {
        ValModel::Param(p) => {
            let mut map = FastHashMap::default();
            map.insert(*p, Int::one());
            Some((map, Int::zero()))
        }
        ValModel::Affine(map, c) => Some((map.clone(), c.clone())),
        _ => None,
    }
}

pub(super) fn sub_affine(
    mut lm: FastHashMap<u32, Int>,
    lc: Int,
    rm: FastHashMap<u32, Int>,
    rc: Int,
) -> (FastHashMap<u32, Int>, Int) {
    for (k, v) in rm {
        let neg = v.neg();
        let next = lm.get(&k).map_or_else(|| neg.clone(), |old| old.add(&neg));
        if next.is_zero() {
            lm.remove(&k);
        } else {
            lm.insert(k, next);
        }
    }
    (lm, lc.sub(&rc))
}

pub(super) fn affine_le(map: &FastHashMap<u32, Int>, bound: Int) -> LinearIneq {
    let mut terms: Vec<LinearTerm> = map
        .iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|(&var, c)| LinearTerm {
            var,
            coeff: c.clone(),
        })
        .collect();
    terms.sort_unstable_by_key(|t| t.var);
    LinearIneq { terms, bound }
}

pub(super) fn affine_ge(map: &FastHashMap<u32, Int>, min_val: Int) -> LinearIneq {
    let mut terms: Vec<LinearTerm> = map
        .iter()
        .filter(|(_, c)| !c.is_zero())
        .map(|(&var, c)| LinearTerm {
            var,
            coeff: c.neg(),
        })
        .collect();
    terms.sort_unstable_by_key(|t| t.var);
    LinearIneq {
        terms,
        bound: min_val.neg(),
    }
}

pub(super) fn collect_edge_fact_bounds(
    module: &ZirModule,
    vid: ValueId,
    param_idx: u32,
    out: &mut Vec<LinearIneq>,
    param_lbs: &mut FastHashMap<u32, Int>,
) {
    if let Some(iv) = module
        .edge_fact(vid)
        .and_then(|ef| ef.domain.as_ref())
        .and_then(|d| d.interval.as_ref())
    {
        if let Some(lo) = &iv.lo {
            param_lbs.insert(param_idx, lo.clone());
            out.push(LinearIneq {
                terms: vec![LinearTerm {
                    var: param_idx,
                    coeff: Int::from(-1),
                }],
                bound: lo.neg(),
            });
        }
        if let Some(hi) = &iv.hi {
            out.push(LinearIneq {
                terms: vec![LinearTerm {
                    var: param_idx,
                    coeff: Int::one(),
                }],
                bound: hi.clone(),
            });
        }
    }
}

pub(super) fn project_slot_guards(guards: &[LinearIneq], src_param: u32) -> Vec<LinearIneq> {
    guards
        .iter()
        .filter_map(|g| match g.terms.as_slice() {
            [t] if t.var == src_param => Some(LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: t.coeff.clone(),
                }],
                bound: g.bound.clone(),
            }),
            _ => None,
        })
        .collect()
}

pub(super) fn push_slot_arg_ineqs(src_param: u32, arg_m: &ValModel, out: &mut Vec<LinearIneq>) {
    match arg_m {
        ValModel::Param(p) if *p == src_param => {
            out.push(LinearIneq::from_pairs(&[(0, -1), (1, 1)], 0));
            out.push(LinearIneq::from_pairs(&[(0, 1), (1, -1)], 0));
        }
        ValModel::Affine(map, c) if map.len() == 1 && map.get(&src_param) == Some(&Int::one()) => {
            out.push(LinearIneq {
                terms: vec![
                    LinearTerm {
                        var: 0,
                        coeff: Int::from(-1),
                    },
                    LinearTerm {
                        var: 1,
                        coeff: Int::one(),
                    },
                ],
                bound: c.clone(),
            });
            out.push(LinearIneq {
                terms: vec![
                    LinearTerm {
                        var: 0,
                        coeff: Int::one(),
                    },
                    LinearTerm {
                        var: 1,
                        coeff: Int::from(-1),
                    },
                ],
                bound: c.neg(),
            });
        }
        ValModel::DivParam { param, divisor } if *param == src_param => {
            out.push(LinearIneq {
                terms: vec![
                    LinearTerm {
                        var: 0,
                        coeff: Int::from(-1),
                    },
                    LinearTerm {
                        var: 1,
                        coeff: Int::from(*divisor),
                    },
                ],
                bound: Int::zero(),
            });
            out.push(LinearIneq {
                terms: vec![
                    LinearTerm {
                        var: 0,
                        coeff: Int::one(),
                    },
                    LinearTerm {
                        var: 1,
                        coeff: Int::from(*divisor).neg(),
                    },
                ],
                bound: Int::from(divisor.saturating_sub(1)),
            });
        }
        _ => {}
    }
}

pub(super) fn push_measure_arg_ineqs(y_var: u32, arg_m: &ValModel, out: &mut Vec<LinearIneq>) {
    if let Some((map, c)) = to_affine(arg_m) {
        let mut hi_map = FastHashMap::default();
        let mut lo_map = FastHashMap::default();
        for (k, v) in &map {
            hi_map.insert(*k, v.neg());
            lo_map.insert(*k, v.clone());
        }
        hi_map.insert(y_var, Int::one());
        lo_map.insert(y_var, Int::from(-1));
        out.push(affine_le(&hi_map, c.clone()));
        out.push(affine_le(&lo_map, c.neg()));
    }
}
