//! Strictly iterative `O(N)` ZIR-to-`EGraph` lowering with maximal-tree
//! associative-commutative flattening (`R7-02a/egraph-scale`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_num::Int;
use zed_zir::{
    ConstVal, FuncDef, FuncId, NodeKind, PrimOp, Purity, Region, ValueId, ZirModule, ZirType,
};

use super::super::core::EGraph;
use super::super::node::{EAcOp, EBinOp, EClassId, EGraphError, ENode, EUnaryOp};
use super::{
    TAG_IEEE_FABS, TAG_IEEE_FADD, TAG_IEEE_FDIV, TAG_IEEE_FMUL, TAG_IEEE_FNEG, TAG_IEEE_FSUB,
    ZirBridgeError,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ScalarTy {
    Int,
    Bool,
    F64,
    F32,
    Rat,
}

const MAX_BRIDGE_CONST_INT_BITS: u64 = 4096;

#[derive(Default)]
pub(super) struct LowerEnv {
    pub(super) vals: FastHashMap<ValueId, (EClassId, ScalarTy)>,
    pub(super) const_ints: FastHashMap<ValueId, Int>,
}

/// Evaluates exact total integer `PrimOp`s on already-known constant inputs so
/// public constant shift/divisor expressions (e.g. `32 - 16`) qualify as total
/// RHS operands during ZIR <-> E-Graph lowering and sub-DAG scanning.
pub(super) fn record_const_int_prim(
    out_vid: ValueId,
    out_ty: ScalarTy,
    kind: NodeKind,
    ins: &[ValueId],
    env: &mut LowerEnv,
) {
    if out_ty == ScalarTy::Int
        && let NodeKind::Prim(op) = kind
        && let Some(val) = eval_const_int_prim(op, ins, &env.const_ints)
    {
        env.const_ints.insert(out_vid, val);
    }
}

pub(super) fn eval_const_int_prim(
    op: PrimOp,
    ins: &[ValueId],
    const_ints: &FastHashMap<ValueId, Int>,
) -> Option<Int> {
    match (op, ins) {
        (PrimOp::Neg, &[a]) => Some(const_ints.get(&a)?.neg()),
        (PrimOp::Abs, &[a]) => Some(const_ints.get(&a)?.abs()),
        (PrimOp::Add, &[a, b]) => {
            let (x, y) = (const_ints.get(&a)?, const_ints.get(&b)?);
            (x.bit_len().max(y.bit_len()) < MAX_BRIDGE_CONST_INT_BITS).then(|| x.add(y))
        }
        (PrimOp::Sub, &[a, b]) => {
            let (x, y) = (const_ints.get(&a)?, const_ints.get(&b)?);
            (x.bit_len().max(y.bit_len()) < MAX_BRIDGE_CONST_INT_BITS).then(|| x.sub(y))
        }
        (PrimOp::Mul, &[a, b]) => {
            let (x, y) = (const_ints.get(&a)?, const_ints.get(&b)?);
            let ok = x.is_zero()
                || y.is_zero()
                || x.bit_len().saturating_add(y.bit_len()) <= MAX_BRIDGE_CONST_INT_BITS;
            ok.then(|| x.mul(y))
        }
        _ => None,
    }
}

type AcTreeAnalysis = (
    FastHashMap<ValueId, u32>,
    FastHashMap<ValueId, (EAcOp, [ValueId; 2])>,
    FastHashMap<ValueId, u32>,
);

pub(super) fn resolve_single_result_func(
    module: &ZirModule,
    func: FuncId,
) -> Result<(&FuncDef, &Region), ZirBridgeError> {
    let Some(fdef) = module.funcs.get(func) else {
        return Err(ZirBridgeError::InvalidFunction { func });
    };
    let Some(region) = module.regions.get(fdef.body) else {
        return Err(ZirBridgeError::InvalidFunction { func });
    };
    if region.results.len() != 1 {
        return Err(ZirBridgeError::InvalidFunction { func });
    }
    Ok((fdef, region))
}

pub(super) fn checked_scalar_ty(
    module: &ZirModule,
    vid: ValueId,
) -> Result<ScalarTy, ZirBridgeError> {
    let Some(fact) = module.edge_facts.get(vid.0 as usize) else {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "missing edge fact",
        });
    };
    if fact.purity != Purity::Pure {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "non-pure edge fact",
        });
    }
    match &fact.ty {
        ZirType::Int => Ok(ScalarTy::Int),
        ZirType::Bool => Ok(ScalarTy::Bool),
        ZirType::F64 => Ok(ScalarTy::F64),
        ZirType::F32 => Ok(ScalarTy::F32),
        ZirType::Rat => Ok(ScalarTy::Rat),
        _ => Err(ZirBridgeError::UnsupportedNode {
            detail: "unsupported value type",
        }),
    }
}

/// Lowers pure, statically typed, total scalar single-result ZIR function `func`
/// strictly iteratively into `eg`, returning the root [`EClassId`] of `body.results[0]`.
///
/// Flattens only maximal single-use associative-commutative trees in `O(N)`
/// total work so long `Add`/`Mul`/bitwise/logical chains never materialize
/// quadratic intermediate prefix multisets.
pub fn lower_zir_func_to_egraph(
    module: &ZirModule,
    func: FuncId,
    eg: &mut EGraph,
    secret_params: &[u32],
) -> Result<EClassId, ZirBridgeError> {
    let (_, region) = resolve_single_result_func(module, func)?;
    let mut env = LowerEnv::default();
    let mut val_tys: FastHashMap<ValueId, ScalarTy> = FastHashMap::default();
    for (idx, &param_vid) in region.params.iter().enumerate() {
        let ty = checked_scalar_ty(module, param_vid)?;
        let slot = u32::try_from(idx).unwrap_or(u32::MAX);
        let cls = eg.add(ENode::Var(slot))?;
        if secret_params.contains(&slot) {
            eg.mark_secret(cls)?;
        }
        env.vals.insert(param_vid, (cls, ty));
        val_tys.insert(param_vid, ty);
    }

    let (uses, ac_defs, same_op_uses) = analyze_ac_trees(module, region, &mut val_tys)?;
    let is_internal_ac = |vid: ValueId, op: EAcOp| -> bool {
        ac_defs.get(&vid).is_some_and(|&(def_op, _)| def_op == op)
            && uses.get(&vid).copied() == Some(1)
            && same_op_uses.get(&vid).copied() == Some(1)
    };

    for &nid in &region.nodes {
        let Some(node) = module.nodes.get(nid) else {
            return Err(ZirBridgeError::UnsupportedNode {
                detail: "missing node",
            });
        };
        let out_vid = module.node_outputs(nid).unwrap_or(&[])[0];
        let out_ty = val_tys[&out_vid];
        if let Some(&(op, _)) = ac_defs.get(&out_vid) {
            if is_internal_ac(out_vid, op) {
                continue;
            }
            let leaves = collect_maximal_ac_leaves(
                out_vid,
                op,
                &ac_defs,
                &is_internal_ac,
                &env,
                eg.limits().max_ac_arity,
            )?;
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            record_const_int_prim(out_vid, out_ty, node.kind, ins, &mut env);
            let cls = eg.add(ENode::AcMulti(op, leaves))?;
            env.vals.insert(out_vid, (cls, out_ty));
            continue;
        }
        let enode = match node.kind {
            NodeKind::Const(const_id) => {
                lower_const_node(module, const_id, out_vid, out_ty, &mut env)?
            }
            NodeKind::Prim(op) => {
                let ins = module.node_inputs(nid).unwrap_or(&[]);
                let en = lower_prim_node(op, ins, out_ty, &env)?;
                record_const_int_prim(out_vid, out_ty, node.kind, ins, &mut env);
                en
            }
            _ => {
                return Err(ZirBridgeError::UnsupportedNode {
                    detail: "non-pure node kind",
                });
            }
        };
        let cls = eg.add(enode)?;
        env.vals.insert(out_vid, (cls, out_ty));
    }

    let _ = checked_scalar_ty(module, region.results[0])?;
    env.vals
        .get(&region.results[0])
        .map(|&(cls, _)| cls)
        .ok_or(ZirBridgeError::InvalidFunction { func })
}

fn analyze_ac_trees(
    module: &ZirModule,
    region: &Region,
    val_tys: &mut FastHashMap<ValueId, ScalarTy>,
) -> Result<AcTreeAnalysis, ZirBridgeError> {
    let mut uses: FastHashMap<ValueId, u32> = FastHashMap::default();
    let mut ac_defs: FastHashMap<ValueId, (EAcOp, [ValueId; 2])> = FastHashMap::default();
    let mut same_op_uses: FastHashMap<ValueId, u32> = FastHashMap::default();
    for &nid in &region.nodes {
        let Some(node) = module.nodes.get(nid) else {
            return Err(ZirBridgeError::UnsupportedNode {
                detail: "missing node",
            });
        };
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        if outs.len() != 1 {
            return Err(ZirBridgeError::UnsupportedNode {
                detail: "non-single-output node",
            });
        }
        let out_vid = outs[0];
        let out_ty = checked_scalar_ty(module, out_vid)?;
        val_tys.insert(out_vid, out_ty);
        if let NodeKind::Prim(op) = node.kind {
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            for &iv in ins {
                *uses.entry(iv).or_insert(0) += 1;
            }
            if let &[a, b] = ins
                && let (Some(&ta), Some(&tb)) = (val_tys.get(&a), val_tys.get(&b))
                && let Some(ac_op) = classify_pure_ac_op(op, ta, tb, out_ty)
            {
                ac_defs.insert(out_vid, (ac_op, [a, b]));
                if ac_defs.get(&a).is_some_and(|&(co, _)| co == ac_op) {
                    *same_op_uses.entry(a).or_insert(0) += 1;
                }
                if ac_defs.get(&b).is_some_and(|&(co, _)| co == ac_op) {
                    *same_op_uses.entry(b).or_insert(0) += 1;
                }
            }
        }
    }
    *uses.entry(region.results[0]).or_insert(0) += 1;
    Ok((uses, ac_defs, same_op_uses))
}

pub(super) const fn classify_pure_ac_op(
    op: PrimOp,
    ta: ScalarTy,
    tb: ScalarTy,
    out_ty: ScalarTy,
) -> Option<EAcOp> {
    match (op, ta, tb, out_ty) {
        (PrimOp::Add, ScalarTy::Int, ScalarTy::Int, ScalarTy::Int) => Some(EAcOp::Add),
        (PrimOp::Mul, ScalarTy::Int, ScalarTy::Int, ScalarTy::Int) => Some(EAcOp::Mul),
        (PrimOp::BitAnd, ScalarTy::Int, ScalarTy::Int, ScalarTy::Int) => Some(EAcOp::BitAnd),
        (PrimOp::BitOr, ScalarTy::Int, ScalarTy::Int, ScalarTy::Int) => Some(EAcOp::BitOr),
        (PrimOp::BitXor, ScalarTy::Int, ScalarTy::Int, ScalarTy::Int) => Some(EAcOp::BitXor),
        (PrimOp::And, ScalarTy::Bool, ScalarTy::Bool, ScalarTy::Bool) => Some(EAcOp::And),
        (PrimOp::Or, ScalarTy::Bool, ScalarTy::Bool, ScalarTy::Bool) => Some(EAcOp::Or),
        _ => None,
    }
}

pub(super) fn collect_maximal_ac_leaves(
    root: ValueId,
    op: EAcOp,
    ac_defs: &FastHashMap<ValueId, (EAcOp, [ValueId; 2])>,
    is_internal_ac: &impl Fn(ValueId, EAcOp) -> bool,
    env: &LowerEnv,
    max_arity: usize,
) -> Result<Vec<EClassId>, ZirBridgeError> {
    let mut leaves = Vec::new();
    let Some(&(_, [lhs, rhs])) = ac_defs.get(&root) else {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "unbound input value",
        });
    };
    let mut stack = vec![rhs, lhs];
    while let Some(vid) = stack.pop() {
        if is_internal_ac(vid, op)
            && let Some(&(_, [a, b])) = ac_defs.get(&vid)
        {
            let projected = leaves.len().saturating_add(stack.len()).saturating_add(2);
            if projected > max_arity {
                return Err(ZirBridgeError::EGraph(EGraphError::AcArityLimitExceeded {
                    arity: projected,
                    limit: max_arity,
                }));
            }
            stack.push(b);
            stack.push(a);
            continue;
        }
        let Some(&(cls, _)) = env.vals.get(&vid) else {
            return Err(ZirBridgeError::UnsupportedNode {
                detail: "unbound input value",
            });
        };
        leaves.push(cls);
        if leaves.len() > max_arity {
            return Err(ZirBridgeError::EGraph(EGraphError::AcArityLimitExceeded {
                arity: leaves.len(),
                limit: max_arity,
            }));
        }
    }
    Ok(leaves)
}

pub(super) fn lower_const_node(
    module: &ZirModule,
    const_id: zed_zir::ConstId,
    out_vid: ValueId,
    out_ty: ScalarTy,
    env: &mut LowerEnv,
) -> Result<ENode, ZirBridgeError> {
    let Some(cv) = module.consts.get(const_id) else {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "missing constant",
        });
    };
    match (cv, out_ty) {
        (ConstVal::Int(v), ScalarTy::Int) => {
            env.const_ints.insert(out_vid, v.clone());
            Ok(ENode::ConstInt(v.clone()))
        }
        (ConstVal::Rat(r), ScalarTy::Rat) => Ok(ENode::ConstRat(r.clone())),
        (ConstVal::F64(f), ScalarTy::F64) => Ok(ENode::ConstF64(*f)),
        (ConstVal::F32(f), ScalarTy::F32) => Ok(ENode::ConstF32(*f)),
        (ConstVal::Bool(b), ScalarTy::Bool) => Ok(ENode::ConstBool(*b)),
        _ => Err(ZirBridgeError::UnsupportedNode {
            detail: "constant type mismatch or unsupported literal",
        }),
    }
}

pub(super) fn lower_prim_node(
    op: PrimOp,
    ins: &[ValueId],
    out_ty: ScalarTy,
    env: &LowerEnv,
) -> Result<ENode, ZirBridgeError> {
    let mut args = Vec::with_capacity(ins.len());
    let mut in_tys = Vec::with_capacity(ins.len());
    for &iv in ins {
        let Some(&(cls, ty)) = env.vals.get(&iv) else {
            return Err(ZirBridgeError::UnsupportedNode {
                detail: "unbound input value",
            });
        };
        args.push(cls);
        in_tys.push(ty);
    }

    if in_tys
        .first()
        .is_some_and(|t| matches!(t, ScalarTy::F64 | ScalarTy::F32))
    {
        return lower_ieee_float_prim(op, args, &in_tys, out_ty);
    }
    if in_tys.first() == Some(&ScalarTy::Bool) {
        return lower_bool_prim(op, &args, &in_tys, out_ty);
    }
    if in_tys.first() == Some(&ScalarTy::Int) {
        let rhs_const = ins.get(1).and_then(|iv| env.const_ints.get(iv));
        return lower_int_prim(op, &args, &in_tys, out_ty, rhs_const);
    }
    Err(ZirBridgeError::UnsupportedNode {
        detail: "unsupported prim operand type",
    })
}

fn lower_ieee_float_prim(
    op: PrimOp,
    args: Vec<EClassId>,
    in_tys: &[ScalarTy],
    out_ty: ScalarTy,
) -> Result<ENode, ZirBridgeError> {
    let ty = in_tys[0];
    if out_ty != ty || !in_tys.iter().all(|&t| t == ty) {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "heterogeneous float prim types",
        });
    }
    let tag = match (op, args.len()) {
        (PrimOp::Add, 2) => TAG_IEEE_FADD,
        (PrimOp::Sub, 2) => TAG_IEEE_FSUB,
        (PrimOp::Mul, 2) => TAG_IEEE_FMUL,
        (PrimOp::Div, 2) => TAG_IEEE_FDIV,
        (PrimOp::Neg, 1) => TAG_IEEE_FNEG,
        (PrimOp::Abs, 1) => TAG_IEEE_FABS,
        _ => {
            return Err(ZirBridgeError::UnsupportedNode {
                detail: "unsupported float prim op",
            });
        }
    };
    Ok(ENode::Op { tag, args })
}

fn lower_bool_prim(
    op: PrimOp,
    args: &[EClassId],
    in_tys: &[ScalarTy],
    out_ty: ScalarTy,
) -> Result<ENode, ZirBridgeError> {
    if out_ty != ScalarTy::Bool || !in_tys.iter().all(|&t| t == ScalarTy::Bool) {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "heterogeneous bool prim types",
        });
    }
    match (op, args) {
        (PrimOp::Not, &[a]) => Ok(ENode::Unary(EUnaryOp::Not, a)),
        (PrimOp::Eq, &[a, b]) => Ok(ENode::Binary(EBinOp::Eq, a, b)),
        (PrimOp::Ne, &[a, b]) => Ok(ENode::Binary(EBinOp::Ne, a, b)),
        _ => Err(ZirBridgeError::UnsupportedNode {
            detail: "unsupported bool prim op",
        }),
    }
}

fn is_small_nonneg_const(rhs: Option<&Int>) -> bool {
    rhs.and_then(Int::to_i64)
        .is_some_and(|n| (0..=64).contains(&n))
}

fn lower_int_prim(
    op: PrimOp,
    args: &[EClassId],
    in_tys: &[ScalarTy],
    out_ty: ScalarTy,
    rhs_const: Option<&Int>,
) -> Result<ENode, ZirBridgeError> {
    if !in_tys.iter().all(|&t| t == ScalarTy::Int) {
        return Err(ZirBridgeError::UnsupportedNode {
            detail: "heterogeneous int prim types",
        });
    }
    match (op, args, out_ty) {
        (PrimOp::Neg, &[a], ScalarTy::Int) => Ok(ENode::Unary(EUnaryOp::Neg, a)),
        (PrimOp::Abs, &[a], ScalarTy::Int) => Ok(ENode::Unary(EUnaryOp::Abs, a)),
        (PrimOp::BitNot, &[a], ScalarTy::Int) => Ok(ENode::Unary(EUnaryOp::BitNot, a)),
        (PrimOp::Sub, &[a, b], ScalarTy::Int) => Ok(ENode::Binary(EBinOp::Sub, a, b)),
        (PrimOp::Div, &[a, b], ScalarTy::Int) if rhs_const.is_some_and(|k| !k.is_zero()) => {
            Ok(ENode::Binary(EBinOp::Div, a, b))
        }
        (PrimOp::Mod, &[a, b], ScalarTy::Int) if rhs_const.is_some_and(Int::is_positive) => {
            Ok(ENode::Binary(EBinOp::Mod, a, b))
        }
        (PrimOp::Shr, &[a, b], ScalarTy::Int) if rhs_const.is_some_and(|k| *k >= Int::zero()) => {
            Ok(ENode::Binary(EBinOp::Shr, a, b))
        }
        (PrimOp::Shl, &[a, b], ScalarTy::Int) if is_small_nonneg_const(rhs_const) => {
            Ok(ENode::Binary(EBinOp::Shl, a, b))
        }
        (PrimOp::Pow, &[a, b], ScalarTy::Int) if is_small_nonneg_const(rhs_const) => {
            Ok(ENode::Binary(EBinOp::Pow, a, b))
        }
        (PrimOp::Eq, &[a, b], ScalarTy::Bool) => Ok(ENode::Binary(EBinOp::Eq, a, b)),
        (PrimOp::Ne, &[a, b], ScalarTy::Bool) => Ok(ENode::Binary(EBinOp::Ne, a, b)),
        (PrimOp::Lt, &[a, b], ScalarTy::Bool) => Ok(ENode::Binary(EBinOp::Lt, a, b)),
        (PrimOp::Le, &[a, b], ScalarTy::Bool) => Ok(ENode::Binary(EBinOp::Le, a, b)),
        (PrimOp::Gt, &[a, b], ScalarTy::Bool) => Ok(ENode::Binary(EBinOp::Gt, a, b)),
        (PrimOp::Ge, &[a, b], ScalarTy::Bool) => Ok(ENode::Binary(EBinOp::Ge, a, b)),
        _ => Err(ZirBridgeError::UnsupportedNode {
            detail: "unsupported or non-total int prim op",
        }),
    }
}
