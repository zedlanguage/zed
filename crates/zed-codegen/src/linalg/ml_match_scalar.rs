//! General-purpose scalar & elementwise ZIR pattern matchers (`Wave O27`).
//!
//! Recognizes pure elementwise `[f64] -> [f64]` maps (including central
//! finite-difference `grad` combinator calls over pure scalar lambdas),
//! IEEE-754 binary-search `f64 -> int` truncation loops, and binary
//! exponentiation `2^exp` loops.

#![forbid(unsafe_code)]

use zed_zir::{ConstVal, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use super::ml_match::{MlKernel, ScalarF64Expr};
use super::ml_view_cg::ZirView;

/// Returns `true` when `val` is a `Const(Unit)` placeholder slot value.
fn is_unit_slot(v: &ZirView<'_>, next: ValueId, init: ValueId) -> bool {
    is_const_unit(v, next) || is_const_unit(v, init)
}

fn is_const_unit(v: &ZirView<'_>, val: ValueId) -> bool {
    v.producer(v.resolve(val))
        .and_then(|nid| v.m.nodes.get(nid))
        .and_then(|node| match node.kind {
            NodeKind::Const(cid) => v.m.const_val(cid),
            _ => None,
        })
        .is_some_and(|c| matches!(c, ConstVal::Unit))
}

fn build_scalar_prim(
    op: PrimOp,
    ins: &[ValueId],
    mut rec: impl FnMut(ValueId) -> Option<ScalarF64Expr>,
) -> Option<ScalarF64Expr> {
    match (op, ins) {
        (PrimOp::Neg, [a]) => rec(*a).map(|x| ScalarF64Expr::Neg(Box::new(x))),
        (PrimOp::Add, [a, b]) => rec(*a)
            .zip(rec(*b))
            .map(|(x, y)| ScalarF64Expr::Add(Box::new(x), Box::new(y))),
        (PrimOp::Sub, [a, b]) => rec(*a)
            .zip(rec(*b))
            .map(|(x, y)| ScalarF64Expr::Sub(Box::new(x), Box::new(y))),
        (PrimOp::Mul, [a, b]) => rec(*a)
            .zip(rec(*b))
            .map(|(x, y)| ScalarF64Expr::Mul(Box::new(x), Box::new(y))),
        (PrimOp::Div, [a, b]) => rec(*a)
            .zip(rec(*b))
            .map(|(x, y)| ScalarF64Expr::Div(Box::new(x), Box::new(y))),
        _ => None,
    }
}

/// Matches pure elementwise `[f64] -> [f64]` maps:
/// `loop i { initial .out = []; while i < xs.len; out' = out.push(expr(xs[i])); }.out`.
pub(crate) fn match_elem_f64_map(
    v: &ZirView<'_>,
    params: &[ValueId],
    res: ValueId,
) -> Option<MlKernel> {
    if params.len() != 1 {
        return None;
    }
    let row_p = params[0];
    let (th, body) = v.theta_of(res)?;
    let slots = v.theta_slots(th, body);
    let active = slots
        .iter()
        .filter(|s| s.next != s.param && !is_unit_slot(v, s.next, s.init))
        .count();
    let i_slot = (active == 2).then(|| v.induction_slot(&slots)).flatten()?;
    let ok_bound = v
        .theta_upper_bound(body, i_slot.param)
        .and_then(|b| v.unary(b, PrimOp::ArrayLen))
        .is_some_and(|a| v.resolve(a) == row_p);
    let elem = ok_bound
        .then(|| slots.iter().find_map(|&s| v.push_builder_elem(s)))
        .flatten()?;
    extract_scalar_f64_expr(v, elem, row_p, i_slot.param, 0)
        .map(|expr| MlKernel::ElemF64Map { expr })
}

fn inline_unary_helper(
    v: &ZirView<'_>,
    fid: zed_zir::FuncId,
    arg_expr: &ScalarF64Expr,
    depth: u32,
) -> Option<ScalarF64Expr> {
    let fbody = v.m.funcs.get(fid)?.body;
    let freg = v.m.regions.get(fbody)?;
    (freg.params.len() == 1 && freg.results.len() == 1 && !v.has_effects_or_indirect(fbody))
        .then(|| extract_scalar_f64_subst(v, freg.results[0], freg.params[0], arg_expr, depth))
        .flatten()
}

fn extract_scalar_f64_expr(
    v: &ZirView<'_>,
    val: ValueId,
    arr_p: ValueId,
    idx_p: ValueId,
    depth: u32,
) -> Option<ScalarF64Expr> {
    if depth > 24 {
        return None;
    }
    if let Some(c) = v.const_f64(val) {
        return Some(ScalarF64Expr::Const(c));
    }
    if v.array_read(val)
        .is_some_and(|(a, i)| v.resolve(a) == arr_p && v.resolve(i) == idx_p)
    {
        return Some(ScalarF64Expr::Input);
    }
    if let Some((op, ins)) = v.prim(val) {
        return build_scalar_prim(op, ins, |u| {
            extract_scalar_f64_expr(v, u, arr_p, idx_p, depth + 1)
        });
    }
    v.direct_apply(val).and_then(|(fid, args)| match args {
        [a0] => extract_scalar_f64_expr(v, *a0, arr_p, idx_p, depth + 1)
            .and_then(|e| inline_unary_helper(v, fid, &e, depth + 1)),
        [_, _, _] => extract_ho_scalar_fd(v, fid, args, arr_p, idx_p, depth + 1),
        _ => None,
    })
}

/// Inline-substitutes a pure 3-argument higher-order scalar helper of the form
/// `helper(f: f64 -> f64, x: f64, eps: f64) -> f64` (such as central
/// finite-difference `(f(x + eps) - f(x - eps)) / (2.0 * eps)`).
fn extract_ho_scalar_fd(
    v: &ZirView<'_>,
    fid: zed_zir::FuncId,
    args: &[ValueId],
    arr_p: ValueId,
    idx_p: ValueId,
    depth: u32,
) -> Option<ScalarF64Expr> {
    let lam_body = v
        .producer(v.resolve(args[0]))
        .and_then(|nid| v.m.nodes.get(nid))
        .and_then(|n| match n.kind {
            NodeKind::Lambda {
                body,
                param_count: 1,
                result_count: 1,
            } if !v.has_effects_or_indirect(body) => Some(body),
            _ => None,
        })?;
    let (lam_p, lam_res) =
        v.m.regions
            .get(lam_body)
            .and_then(|r| r.params.first().copied().zip(r.results.first().copied()))?;
    let x_expr = extract_scalar_f64_expr(v, args[1], arr_p, idx_p, depth + 1)?;
    let eps_expr = extract_scalar_f64_expr(v, args[2], arr_p, idx_p, depth + 1)?;
    let hreg =
        v.m.funcs
            .get(fid)
            .and_then(|f| v.m.regions.get(f.body))
            .filter(|r| r.params.len() == 3 && r.results.len() == 1)?;
    let env = HoScalarEnv {
        f_param: hreg.params[0],
        x_param: hreg.params[1],
        eps_param: hreg.params[2],
        lam_p,
        lam_res,
        x_expr: &x_expr,
        eps_expr: &eps_expr,
    };
    subst_ho_body(v, hreg.results[0], &env, depth + 1)
}

struct HoScalarEnv<'a> {
    f_param: ValueId,
    x_param: ValueId,
    eps_param: ValueId,
    lam_p: ValueId,
    lam_res: ValueId,
    x_expr: &'a ScalarF64Expr,
    eps_expr: &'a ScalarF64Expr,
}

fn subst_ho_body(
    v: &ZirView<'_>,
    val: ValueId,
    env: &HoScalarEnv<'_>,
    depth: u32,
) -> Option<ScalarF64Expr> {
    if depth > 24 {
        return None;
    }
    let rv = v.resolve(val);
    if rv == env.x_param {
        return Some(env.x_expr.clone());
    }
    if rv == env.eps_param {
        return Some(env.eps_expr.clone());
    }
    if let Some(c) = v.const_f64(rv) {
        return Some(ScalarF64Expr::Const(c));
    }
    v.producer(rv).and_then(|nid| {
        let kind = v.m.nodes.get(nid)?.kind;
        let ins = v.m.node_inputs(nid)?;
        match kind {
            NodeKind::Apply {
                target: zed_zir::ApplyTarget::Indirect,
            } if ins.len() == 2 && v.resolve(ins[0]) == env.f_param => {
                subst_ho_body(v, ins[1], env, depth + 1).and_then(|arg_e| {
                    extract_scalar_f64_subst(v, env.lam_res, env.lam_p, &arg_e, depth + 1)
                })
            }
            NodeKind::Prim(op) => {
                build_scalar_prim(op, ins, |u| subst_ho_body(v, u, env, depth + 1))
            }
            _ => None,
        }
    })
}

fn extract_scalar_f64_subst(
    v: &ZirView<'_>,
    val: ValueId,
    param: ValueId,
    arg_expr: &ScalarF64Expr,
    depth: u32,
) -> Option<ScalarF64Expr> {
    if depth > 24 {
        return None;
    }
    if v.resolve(val) == param {
        return Some(arg_expr.clone());
    }
    if let Some(c) = v.const_f64(val) {
        return Some(ScalarF64Expr::Const(c));
    }
    if let Some((fid, [a0])) = v.direct_apply(val) {
        return extract_scalar_f64_subst(v, *a0, param, arg_expr, depth + 1)
            .and_then(|inner| inline_unary_helper(v, fid, &inner, depth + 1));
    }
    v.prim(val).and_then(|(op, ins)| {
        build_scalar_prim(op, ins, |u| {
            extract_scalar_f64_subst(v, u, param, arg_expr, depth + 1)
        })
    })
}

/// Matches IEEE-754 binary-search `f64 -> int` truncation toward zero.
pub(crate) fn match_trunc_f64(
    v: &ZirView<'_>,
    params: &[ValueId],
    res: ValueId,
) -> Option<MlKernel> {
    if params.len() != 1 {
        return None;
    }
    let x_p = params[0];
    let fbody = v.producer(res).and_then(|nid| {
        let node = v.m.nodes.get(nid)?;
        let cond = matches!(node.kind, NodeKind::Gamma { .. })
            .then(|| v.m.node_inputs(nid).and_then(|ins| ins.first().copied()))
            .flatten()?;
        v.binary(cond, PrimOp::Lt)
            .filter(|&(lhs, rhs)| v.resolve(lhs) == x_p && v.const_f64(rhs) == Some(0.0))
            .map(|_| node.region)
    })?;
    let mut thetas = Vec::new();
    collect_thetas_in(v.m, fbody, &mut thetas);
    let ok = thetas.len() == 2
        && thetas.iter().any(|&(_, b)| {
            region_has_const(
                v.m,
                b,
                |c| matches!(c, ConstVal::Int(i) if i.as_small() == Some(53)),
            )
        })
        && thetas.iter().any(|&(_, b)| {
            region_has_const(v.m, b, |c| matches!(c, ConstVal::F64(f) if f.get() == 0.5))
        })
        && thetas
            .iter()
            .all(|&(th, b)| v.theta_slots(th, b).len() >= 4);
    ok.then_some(MlKernel::TruncF64ToInt)
}

/// Matches binary-exponentiation `int -> f64` power of two (`2^exp`).
pub(crate) fn match_pow2_f64(
    v: &ZirView<'_>,
    params: &[ValueId],
    res: ValueId,
) -> Option<MlKernel> {
    if params.len() != 1 {
        return None;
    }
    let (th, body) = v.theta_of(res)?;
    let slots = v.theta_slots(th, body);
    let active = slots
        .iter()
        .filter(|s| s.next != s.param && !is_unit_slot(v, s.next, s.init))
        .count();
    let fbody = (3..=4)
        .contains(&active)
        .then(|| {
            v.producer(res)
                .and_then(|n| v.m.nodes.get(n))
                .map(|n| n.region)
        })
        .flatten()?;
    let has_acc1 = slots.iter().any(|s| v.const_f64(s.init) == Some(1.0));
    let has_shr1 = slots.iter().any(|s| {
        v.binary(s.next, PrimOp::Shr)
            .is_some_and(|(a, b)| a == s.param && v.const_int(b) == Some(1))
    });
    let has_sq = slots
        .iter()
        .any(|s| v.binary(s.next, PrimOp::Mul) == Some((s.param, s.param)));
    let has_two = region_has_const(
        v.m,
        fbody,
        |c| matches!(c, ConstVal::F64(f) if f.get() == 2.0),
    );
    let has_half = region_has_const(
        v.m,
        fbody,
        |c| matches!(c, ConstVal::F64(f) if f.get() == 0.5),
    );
    (has_acc1 && has_shr1 && has_sq && has_two && has_half).then_some(MlKernel::Pow2IntToF64)
}

fn collect_thetas_in(m: &ZirModule, root: RegionId, out: &mut Vec<(zed_zir::NodeId, RegionId)>) {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for (&nid, node) in m
            .regions
            .get(rid)
            .into_iter()
            .flat_map(|r| r.nodes.iter())
            .filter_map(|nid| m.nodes.get(*nid).map(|n| (nid, n)))
        {
            match node.kind {
                NodeKind::Theta { body } => {
                    out.push((nid, body));
                    stack.push(body);
                }
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(m.gamma_branches(branches).unwrap_or(&[]));
                }
                _ => {}
            }
        }
    }
}

fn region_has_const(m: &ZirModule, root: RegionId, pred: impl Fn(&ConstVal) -> bool) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for node in m
            .regions
            .get(rid)
            .into_iter()
            .flat_map(|r| r.nodes.iter())
            .filter_map(|&nid| m.nodes.get(nid))
        {
            match node.kind {
                NodeKind::Const(cid) if m.const_val(cid).is_some_and(&pred) => return true,
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(m.gamma_branches(branches).unwrap_or(&[]));
                }
                _ => {}
            }
        }
    }
    false
}

#[cfg(test)]
#[path = "ml_match_scalar_tests.rs"]
mod ml_match_scalar_tests;
