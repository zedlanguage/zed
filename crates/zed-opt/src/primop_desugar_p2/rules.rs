//! Pure Phase 2 `PrimOp` desugaring rule classifiers (`crates/zed-opt/src/primop_desugar_p2/rules.rs`).
//!
//! Every rule is `O(1)` per node, strictly checks same-region RVSDG scope and
//! `EdgeFact` types/purity/domains, and preserves IEEE-754 `NaN`/`-0.0` semantics
//! and arbitrary-precision `int` exactness.

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_zir::{
    ConstVal, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

/// Category of a Phase 2 desugaring rewrite for reporting.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum DesugarCategory {
    Scalar,
    Cmp,
    BoolBit,
    CollStr,
}

/// Action to apply to a single ZIR node.
#[derive(Clone, Debug)]
pub(super) enum DesugarAction {
    /// Replace all uses of the node's output with an existing same-region value.
    Forward(ValueId),
    /// Rewrite the node in place to a canonical `PrimOp` and input slice.
    RewritePrim(PrimOp, Vec<ValueId>),
    /// Rewrite the node in place to a `ConstVal`.
    ReplaceConst(ConstVal),
}

/// Attempts to classify a pure `PrimOp` node in `rid` for Phase 2 canonical desugaring.
pub(super) fn classify_node(
    module: &ZirModule,
    rid: RegionId,
    prim: PrimOp,
    ins: &[ValueId],
    out: ValueId,
) -> Option<(DesugarCategory, DesugarAction)> {
    if !is_pure_non_state(module, out) {
        return None;
    }
    if let Some(act) = classify_scalar(module, rid, prim, ins, out) {
        return Some((DesugarCategory::Scalar, act));
    }
    if let Some(act) = classify_cmp(module, rid, prim, ins) {
        return Some((DesugarCategory::Cmp, act));
    }
    if let Some(act) = classify_bool_bit(module, rid, prim, ins, out) {
        return Some((DesugarCategory::BoolBit, act));
    }
    classify_coll_str(module, rid, prim, ins, out).map(|act| (DesugarCategory::CollStr, act))
}

fn is_pure_non_state(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| f.purity == Purity::Pure && !matches!(f.ty, ZirType::State(_)))
}

fn val_ty(module: &ZirModule, vid: ValueId) -> Option<&ZirType> {
    module.edge_fact(vid).map(|f| &f.ty)
}

fn def_prim(module: &ZirModule, vid: ValueId, rid: RegionId) -> Option<(PrimOp, &[ValueId])> {
    let vdef = module.values.get(vid)?;
    if vdef.region != rid {
        return None;
    }
    let ValueOrigin::NodeOutput { node, .. } = vdef.origin else {
        return None;
    };
    let NodeKind::Prim(op) = module.nodes.get(node)?.kind else {
        return None;
    };
    let ins = module.node_inputs(node)?;
    Some((op, ins))
}

fn def_const(module: &ZirModule, vid: ValueId, rid: RegionId) -> Option<&ConstVal> {
    let vdef = module.values.get(vid)?;
    if vdef.region != rid {
        return None;
    }
    let ValueOrigin::NodeOutput { node, .. } = vdef.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    module.consts.get(cid)
}

fn is_total_non_float_order(ty: Option<&ZirType>) -> bool {
    matches!(ty, Some(ZirType::Int | ZirType::Bool | ZirType::Str))
}

fn classify_scalar(
    module: &ZirModule,
    rid: RegionId,
    prim: PrimOp,
    ins: &[ValueId],
    out: ValueId,
) -> Option<DesugarAction> {
    match (prim, ins) {
        (PrimOp::Abs, &[x]) => classify_abs(module, rid, x, out),
        (PrimOp::Neg, &[x]) => {
            if let Some((PrimOp::Neg, &[inner])) = def_prim(module, x, rid)
                && matches!(
                    val_ty(module, inner),
                    Some(ZirType::Int | ZirType::F64 | ZirType::F32)
                )
            {
                return Some(DesugarAction::Forward(inner));
            }
            None
        }
        (PrimOp::Pow, &[x, exp])
            if matches!(val_ty(module, x), Some(ZirType::Int))
                && matches!(val_ty(module, out), Some(ZirType::Int)) =>
        {
            match def_const(module, exp, rid) {
                Some(ConstVal::Int(n)) if *n == Int::one() => Some(DesugarAction::Forward(x)),
                Some(ConstVal::Int(n)) if *n == Int::from(2i64) => {
                    Some(DesugarAction::RewritePrim(PrimOp::Mul, vec![x, x]))
                }
                _ => None,
            }
        }
        (PrimOp::CastToInt, &[x]) if matches!(val_ty(module, x), Some(ZirType::Int)) => {
            Some(DesugarAction::Forward(x))
        }
        (PrimOp::CastToF64, &[x]) if matches!(val_ty(module, x), Some(ZirType::F64)) => {
            Some(DesugarAction::Forward(x))
        }
        (PrimOp::CastToStr, &[x]) if matches!(val_ty(module, x), Some(ZirType::Str)) => {
            Some(DesugarAction::Forward(x))
        }
        _ => None,
    }
}

fn classify_abs(
    module: &ZirModule,
    rid: RegionId,
    x: ValueId,
    out: ValueId,
) -> Option<DesugarAction> {
    if let Some((PrimOp::Abs, _)) = def_prim(module, x, rid) {
        return Some(DesugarAction::Forward(x));
    }
    if let Some((PrimOp::Neg, &[inner])) = def_prim(module, x, rid)
        && matches!(
            val_ty(module, inner),
            Some(ZirType::Int | ZirType::F64 | ZirType::F32)
        )
    {
        return Some(DesugarAction::RewritePrim(PrimOp::Abs, vec![inner]));
    }
    if matches!(val_ty(module, x), Some(ZirType::Int))
        && matches!(val_ty(module, out), Some(ZirType::Int))
        && let Some(iv) = module
            .edge_fact(x)
            .and_then(|f| f.domain.as_ref())
            .and_then(|d| d.interval.as_ref())
    {
        if iv.lo.as_ref().is_some_and(|lo| !lo.is_negative()) {
            return Some(DesugarAction::Forward(x));
        }
        if iv.hi.as_ref().is_some_and(|hi| *hi <= Int::zero()) {
            return Some(DesugarAction::RewritePrim(PrimOp::Neg, vec![x]));
        }
    }
    None
}

fn classify_cmp(
    module: &ZirModule,
    rid: RegionId,
    prim: PrimOp,
    ins: &[ValueId],
) -> Option<DesugarAction> {
    match (prim, ins) {
        (PrimOp::Gt, &[a, b]) => Some(DesugarAction::RewritePrim(PrimOp::Lt, vec![b, a])),
        (PrimOp::Ge, &[a, b]) => Some(DesugarAction::RewritePrim(PrimOp::Le, vec![b, a])),
        (PrimOp::Eq | PrimOp::Ne, &[a, b])
            if a.0 > b.0 && is_pure_non_state(module, a) && is_pure_non_state(module, b) =>
        {
            Some(DesugarAction::RewritePrim(prim, vec![b, a]))
        }
        (PrimOp::Not, &[x]) => match def_prim(module, x, rid)? {
            (PrimOp::Eq, &[a, b]) => Some(DesugarAction::RewritePrim(PrimOp::Ne, vec![a, b])),
            (PrimOp::Ne, &[a, b]) => Some(DesugarAction::RewritePrim(PrimOp::Eq, vec![a, b])),
            (PrimOp::Lt, &[a, b])
                if is_total_non_float_order(val_ty(module, a))
                    && is_total_non_float_order(val_ty(module, b)) =>
            {
                Some(DesugarAction::RewritePrim(PrimOp::Le, vec![b, a]))
            }
            (PrimOp::Le, &[a, b])
                if is_total_non_float_order(val_ty(module, a))
                    && is_total_non_float_order(val_ty(module, b)) =>
            {
                Some(DesugarAction::RewritePrim(PrimOp::Lt, vec![b, a]))
            }
            _ => None,
        },
        _ => None,
    }
}

fn classify_bool_bit(
    module: &ZirModule,
    rid: RegionId,
    prim: PrimOp,
    ins: &[ValueId],
    out: ValueId,
) -> Option<DesugarAction> {
    match (prim, ins) {
        (PrimOp::Not, &[x]) => {
            if let Some((PrimOp::Not, &[inner])) = def_prim(module, x, rid)
                && matches!(val_ty(module, inner), Some(ZirType::Bool))
            {
                return Some(DesugarAction::Forward(inner));
            }
            None
        }
        (PrimOp::BitNot, &[x]) => {
            if let Some((PrimOp::BitNot, &[inner])) = def_prim(module, x, rid)
                && matches!(val_ty(module, inner), Some(ZirType::Int))
            {
                return Some(DesugarAction::Forward(inner));
            }
            None
        }
        (PrimOp::And, &[a, b]) if matches!(val_ty(module, out), Some(ZirType::Bool)) => {
            match (def_const(module, a, rid), def_const(module, b, rid)) {
                (Some(ConstVal::Bool(true)), _) => Some(DesugarAction::Forward(b)),
                (_, Some(ConstVal::Bool(true))) => Some(DesugarAction::Forward(a)),
                _ => None,
            }
        }
        (PrimOp::Or, &[a, b]) if matches!(val_ty(module, out), Some(ZirType::Bool)) => {
            match (def_const(module, a, rid), def_const(module, b, rid)) {
                (Some(ConstVal::Bool(false)), _) => Some(DesugarAction::Forward(b)),
                (_, Some(ConstVal::Bool(false))) => Some(DesugarAction::Forward(a)),
                _ => None,
            }
        }
        (PrimOp::Xor, &[a, b]) if matches!(val_ty(module, out), Some(ZirType::Bool)) => {
            match (def_const(module, a, rid), def_const(module, b, rid)) {
                (Some(ConstVal::Bool(false)), _) => Some(DesugarAction::Forward(b)),
                (_, Some(ConstVal::Bool(false))) => Some(DesugarAction::Forward(a)),
                (Some(ConstVal::Bool(true)), _) => {
                    Some(DesugarAction::RewritePrim(PrimOp::Not, vec![b]))
                }
                (_, Some(ConstVal::Bool(true))) => {
                    Some(DesugarAction::RewritePrim(PrimOp::Not, vec![a]))
                }
                _ => Some(DesugarAction::RewritePrim(PrimOp::Ne, vec![a, b])),
            }
        }
        (PrimOp::BitAnd | PrimOp::BitOr, &[a, b])
            if a == b && matches!(val_ty(module, a), Some(ZirType::Int)) =>
        {
            Some(DesugarAction::Forward(a))
        }
        (PrimOp::BitXor, &[a, b]) if a == b && matches!(val_ty(module, a), Some(ZirType::Int)) => {
            Some(DesugarAction::ReplaceConst(ConstVal::Int(Int::zero())))
        }
        _ => None,
    }
}

fn classify_coll_str(
    module: &ZirModule,
    rid: RegionId,
    prim: PrimOp,
    ins: &[ValueId],
    out: ValueId,
) -> Option<DesugarAction> {
    match (prim, ins) {
        (PrimOp::BytesLen, &[x]) => match def_prim(module, x, rid) {
            Some((PrimOp::StrBytes, &[s])) if matches!(val_ty(module, s), Some(ZirType::Str)) => {
                Some(DesugarAction::RewritePrim(PrimOp::StrByteLen, vec![s]))
            }
            Some((PrimOp::BytesMake, elems))
                if elems.iter().all(|&e| is_pure_non_state(module, e)) =>
            {
                let len = i64::try_from(elems.len()).ok()?;
                Some(DesugarAction::ReplaceConst(ConstVal::Int(Int::from(len))))
            }
            _ => None,
        },
        (PrimOp::ArrayLen, &[x]) => {
            let (PrimOp::ArrayMake, elems) = def_prim(module, x, rid)? else {
                return None;
            };
            if !elems.iter().all(|&e| is_pure_non_state(module, e)) {
                return None;
            }
            let len = i64::try_from(elems.len()).ok()?;
            Some(DesugarAction::ReplaceConst(ConstVal::Int(Int::from(len))))
        }
        (PrimOp::StrByteLen, &[x]) => {
            let ConstVal::Str(s) = def_const(module, x, rid)? else {
                return None;
            };
            let len = i64::try_from(s.len()).ok()?;
            Some(DesugarAction::ReplaceConst(ConstVal::Int(Int::from(len))))
        }
        (PrimOp::StrLen, &[x]) => {
            let ConstVal::Str(s) = def_const(module, x, rid)? else {
                return None;
            };
            let len = i64::try_from(s.chars().count()).ok()?;
            Some(DesugarAction::ReplaceConst(ConstVal::Int(Int::from(len))))
        }
        (PrimOp::StrJoin, &[arr, _sep]) if matches!(val_ty(module, out), Some(ZirType::Str)) => {
            let (PrimOp::ArrayMake, elems) = def_prim(module, arr, rid)? else {
                return None;
            };
            match elems {
                [] => Some(DesugarAction::ReplaceConst(ConstVal::Str(String::new()))),
                &[single] if matches!(val_ty(module, single), Some(ZirType::Str)) => {
                    Some(DesugarAction::Forward(single))
                }
                _ => None,
            }
        }
        (PrimOp::ArrayConcat, &[lhs, rhs]) => {
            if matches!(def_prim(module, lhs, rid), Some((PrimOp::ArrayMake, []))) {
                return Some(DesugarAction::Forward(rhs));
            }
            if matches!(def_prim(module, rhs, rid), Some((PrimOp::ArrayMake, []))) {
                return Some(DesugarAction::Forward(lhs));
            }
            None
        }
        (PrimOp::BytesConcat, &[lhs, rhs]) => {
            if matches!(def_prim(module, lhs, rid), Some((PrimOp::BytesMake, []))) {
                return Some(DesugarAction::Forward(rhs));
            }
            if matches!(def_prim(module, rhs, rid), Some((PrimOp::BytesMake, []))) {
                return Some(DesugarAction::Forward(lhs));
            }
            None
        }
        (PrimOp::RangeLen, &[r]) => {
            let (PrimOp::RangeMake { inclusive }, &[lo_v, hi_v]) = def_prim(module, r, rid)? else {
                return None;
            };
            let (Some(ConstVal::Int(lo)), Some(ConstVal::Int(hi))) =
                (def_const(module, lo_v, rid), def_const(module, hi_v, rid))
            else {
                return None;
            };
            let mut span = hi.sub(lo);
            if inclusive {
                span = span.add(&Int::one());
            }
            let clamped = if span.is_negative() {
                Int::zero()
            } else {
                span
            };
            Some(DesugarAction::ReplaceConst(ConstVal::Int(clamped)))
        }
        _ => None,
    }
}
