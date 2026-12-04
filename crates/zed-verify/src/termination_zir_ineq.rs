//! `O(n)` lazy affine value modeling and linear inequality extraction for
//! ZIR-bound termination verification.

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_zir::{PrimOp, ValueId};

use crate::linear::{LinearIneq, LinearTerm};

/// Node inside a per-member lazy affine DAG arena (`O(1)` per `Add`/`Sub`).
enum AffineExpr {
    Param(u32),
    Const(Int),
    Add(usize, usize),
    Sub(usize, usize),
}

/// Arena storing affine expressions without eager map cloning (`O(1)` push).
#[derive(Default)]
pub(crate) struct AffineArena {
    nodes: Vec<AffineExpr>,
}

impl AffineArena {
    pub(crate) fn push_const(&mut self, value: Int) -> usize {
        let id = self.nodes.len();
        self.nodes.push(AffineExpr::Const(value));
        id
    }

    pub(crate) fn push_param(&mut self, param: u32) -> usize {
        let id = self.nodes.len();
        self.nodes.push(AffineExpr::Param(param));
        id
    }

    pub(crate) fn push_add(&mut self, lhs: usize, rhs: usize) -> usize {
        let id = self.nodes.len();
        self.nodes.push(AffineExpr::Add(lhs, rhs));
        id
    }

    pub(crate) fn push_sub(&mut self, lhs: usize, rhs: usize) -> usize {
        let id = self.nodes.len();
        self.nodes.push(AffineExpr::Sub(lhs, rhs));
        id
    }

    fn as_expr_id(&mut self, model: ValModel) -> Option<usize> {
        match model {
            ValModel::Affine(id) => Some(id),
            ValModel::Param(p) => Some(self.push_param(p)),
            _ => None,
        }
    }

    /// Returns the constant integer value when `model` is a direct constant.
    pub(crate) fn as_const_int(&self, model: ValModel) -> Option<&Int> {
        match model {
            ValModel::Affine(id) => match self.nodes.get(id) {
                Some(AffineExpr::Const(c)) => Some(c),
                _ => None,
            },
            _ => None,
        }
    }

    /// Materializes `model` into sparse `(coeffs, constant)` in `O(|reachable DAG|)`.
    pub(crate) fn materialize(&self, model: ValModel) -> Option<(FastHashMap<u32, Int>, Int)> {
        match model {
            ValModel::Param(p) => {
                let mut map = FastHashMap::default();
                map.insert(p, Int::one());
                Some((map, Int::zero()))
            }
            ValModel::Affine(root) => Some(self.materialize_dag(root)),
            _ => None,
        }
    }

    fn materialize_dag(&self, root: usize) -> (FastHashMap<u32, Int>, Int) {
        let mut seen: FastHashSet<usize> = FastHashSet::default();
        let mut postorder: Vec<usize> = Vec::new();
        let mut stack: Vec<(usize, bool)> = vec![(root, false)];
        while let Some((id, expanded)) = stack.pop() {
            if expanded {
                postorder.push(id);
                continue;
            }
            if !seen.insert(id) {
                continue;
            }
            stack.push((id, true));
            if let Some(AffineExpr::Add(a, b) | AffineExpr::Sub(a, b)) = self.nodes.get(id) {
                stack.push((*b, false));
                stack.push((*a, false));
            }
        }
        let mut mults: FastHashMap<usize, Int> = FastHashMap::default();
        mults.insert(root, Int::one());
        let mut coeffs: FastHashMap<u32, Int> = FastHashMap::default();
        let mut const_sum = Int::zero();
        for &id in postorder.iter().rev() {
            let Some(w) = mults.remove(&id) else {
                continue;
            };
            if w.is_zero() {
                continue;
            }
            if let Some(expr) = self.nodes.get(id) {
                match expr {
                    AffineExpr::Param(p) => add_coeff(&mut coeffs, *p, &w),
                    AffineExpr::Const(c) => {
                        const_sum = const_sum.add(&w.mul(c));
                    }
                    AffineExpr::Add(a, b) => {
                        add_mult(&mut mults, *a, &w);
                        add_mult(&mut mults, *b, &w);
                    }
                    AffineExpr::Sub(a, b) => {
                        add_mult(&mut mults, *a, &w);
                        let neg_w = w.neg();
                        add_mult(&mut mults, *b, &neg_w);
                    }
                }
            }
        }
        (coeffs, const_sum)
    }

    /// Converts a lazy `ValModel` into a materialized `FlatArg`.
    pub(crate) fn materialize_arg(&self, model: ValModel) -> FlatArg {
        match model {
            ValModel::Param(p) => FlatArg::Param(p),
            ValModel::SubtermOf(p) => FlatArg::SubtermOf(p),
            ValModel::DivParam { param, divisor } => FlatArg::DivParam { param, divisor },
            ValModel::CallResult(callee) => FlatArg::CallResult(callee),
            ValModel::Affine(root) => {
                let (map, c) = self.materialize_dag(root);
                FlatArg::Affine(map, c)
            }
        }
    }
}

fn add_coeff(map: &mut FastHashMap<u32, Int>, key: u32, delta: &Int) {
    let next = map
        .get(&key)
        .map_or_else(|| delta.clone(), |old| old.add(delta));
    if next.is_zero() {
        map.remove(&key);
    } else {
        map.insert(key, next);
    }
}

fn add_mult(map: &mut FastHashMap<usize, Int>, key: usize, delta: &Int) {
    let next = match map.get(&key) {
        Some(old) => old.add(delta),
        None => delta.clone(),
    };
    if next.is_zero() {
        map.remove(&key);
    } else {
        map.insert(key, next);
    }
}

/// Compact `Copy` value model used during the linear ZIR region walk.
#[derive(Clone, Copy)]
pub(crate) enum ValModel {
    Affine(usize),
    DivParam { param: u32, divisor: i64 },
    Param(u32),
    SubtermOf(u32),
    CallResult(u32),
}

/// Materialized argument / return model attached to intra-SCC call sites.
pub(crate) enum FlatArg {
    Affine(FastHashMap<u32, Int>, Int),
    DivParam { param: u32, divisor: i64 },
    Param(u32),
    SubtermOf(u32),
    CallResult(u32),
}

pub(crate) fn eval_prim_model(
    op: PrimOp,
    inputs: &[ValueId],
    models: &FastHashMap<ValueId, ValModel>,
    arena: &mut AffineArena,
) -> Option<ValModel> {
    match op {
        PrimOp::Add | PrimOp::Sub if inputs.len() == 2 => {
            let lhs = arena.as_expr_id(*models.get(&inputs[0])?)?;
            let rhs = arena.as_expr_id(*models.get(&inputs[1])?)?;
            let id = if matches!(op, PrimOp::Add) {
                arena.push_add(lhs, rhs)
            } else {
                arena.push_sub(lhs, rhs)
            };
            Some(ValModel::Affine(id))
        }
        PrimOp::Div if inputs.len() == 2 => {
            let ValModel::Param(param) = *models.get(&inputs[0])? else {
                return None;
            };
            let rhs_m = *models.get(&inputs[1])?;
            let (rm, rc) = arena.materialize(rhs_m)?;
            if !rm.is_empty() {
                return None;
            }
            let d = rc.as_small()?;
            (d >= 2).then_some(ValModel::DivParam { param, divisor: d })
        }
        PrimOp::AtomPayload | PrimOp::TupleGet(_) | PrimOp::RecordGet(_) => {
            match *models.get(inputs.first()?)? {
                ValModel::Param(p) | ValModel::SubtermOf(p) => Some(ValModel::SubtermOf(p)),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(crate) fn sub_affine(
    mut lm: FastHashMap<u32, Int>,
    lc: Int,
    rm: FastHashMap<u32, Int>,
    rc: Int,
) -> (FastHashMap<u32, Int>, Int) {
    for (k, v) in rm {
        let neg = v.neg();
        add_coeff(&mut lm, k, &neg);
    }
    (lm, lc.sub(&rc))
}

pub(crate) fn affine_le(map: &FastHashMap<u32, Int>, bound: Int) -> LinearIneq {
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

pub(crate) fn affine_ge(map: &FastHashMap<u32, Int>, min_val: Int) -> LinearIneq {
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

/// Extracts `(var, target)` from a single-variable affine difference `±(var - target)`.
pub(crate) fn extract_single_var_target(
    map: &FastHashMap<u32, Int>,
    c: &Int,
) -> Option<(u32, Int)> {
    if map.len() != 1 {
        return None;
    }
    let (&var, coeff) = map.iter().next()?;
    if coeff == &Int::one() {
        Some((var, c.neg()))
    } else if coeff == &Int::from(-1) {
        Some((var, c.clone()))
    } else {
        None
    }
}

pub(crate) fn project_slot_guards(guards: &[LinearIneq], src_param: u32) -> Vec<LinearIneq> {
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

pub(crate) fn push_slot_arg_ineqs(src_param: u32, arg_m: &FlatArg, out: &mut Vec<LinearIneq>) {
    match arg_m {
        FlatArg::Param(p) if *p == src_param => {
            out.push(LinearIneq::from_pairs(&[(0, -1), (1, 1)], 0));
            out.push(LinearIneq::from_pairs(&[(0, 1), (1, -1)], 0));
        }
        FlatArg::Affine(map, c) if map.len() == 1 && map.get(&src_param) == Some(&Int::one()) => {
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
        FlatArg::DivParam { param, divisor } if *param == src_param => {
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

pub(crate) fn push_measure_arg_ineqs(y_var: u32, arg_m: &FlatArg, out: &mut Vec<LinearIneq>) {
    let affine = match arg_m {
        FlatArg::Param(p) => {
            let mut m = FastHashMap::default();
            m.insert(*p, Int::one());
            Some((m, Int::zero()))
        }
        FlatArg::Affine(map, c) => Some((map.clone(), c.clone())),
        _ => None,
    };
    if let Some((map, c)) = affine {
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

/// Builds `(true_ineq, false_ineq)` for an order comparison (`<`, `<=`, `>`, `>=`)
/// between two affine/div value models inside a `Theta` body.
pub(crate) fn build_theta_order_ineqs(
    op: PrimOp,
    lm_v: ValModel,
    rm_v: ValModel,
    arena: &AffineArena,
) -> Option<(LinearIneq, LinearIneq)> {
    if let Some(pair) = build_div_order_ineqs(op, lm_v, rm_v, arena) {
        return Some(pair);
    }
    let (lm, lc) = arena.materialize(lm_v)?;
    let (rm, rc) = arena.materialize(rm_v)?;
    let (dm, dc) = sub_affine(lm, lc, rm, rc);
    match op {
        PrimOp::Lt => Some((
            affine_le(&dm, dc.neg().sub(&Int::one())),
            affine_ge(&dm, dc.neg()),
        )),
        PrimOp::Le => Some((
            affine_le(&dm, dc.neg()),
            affine_ge(&dm, dc.neg().add(&Int::one())),
        )),
        PrimOp::Gt => Some((
            affine_ge(&dm, dc.neg().add(&Int::one())),
            affine_le(&dm, dc.neg()),
        )),
        PrimOp::Ge => Some((
            affine_ge(&dm, dc.neg()),
            affine_le(&dm, dc.neg().sub(&Int::one())),
        )),
        _ => None,
    }
}

fn build_div_order_ineqs(
    op: PrimOp,
    lm_v: ValModel,
    rm_v: ValModel,
    arena: &AffineArena,
) -> Option<(LinearIneq, LinearIneq)> {
    let ValModel::DivParam { param, divisor } = lm_v else {
        return None;
    };
    let c = arena.as_const_int(rm_v)?;
    let lb_quot = match op {
        PrimOp::Gt => c.add(&Int::one()),
        PrimOp::Ge => c.clone(),
        _ => return None,
    };
    if lb_quot < Int::one() || divisor < 2 {
        return None;
    }
    let threshold = lb_quot.mul(&Int::from(divisor));
    let mut dm = FastHashMap::default();
    dm.insert(param, Int::one());
    Some((
        affine_ge(&dm, threshold.clone()),
        affine_le(&dm, threshold.sub(&Int::one())),
    ))
}
