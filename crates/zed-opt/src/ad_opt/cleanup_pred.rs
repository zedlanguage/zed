//! Pure-node DCE eligibility, type-equality, zero/one constant, and atom-union
//! predicates for [`super::cleanup::optimize_ad_module`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_num::{Int, Rat};
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, Purity, ValueId, ZirModule, ZirType};

pub(super) fn is_dce_safe_node(src: &ZirModule, nid: NodeId) -> bool {
    let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
        return false;
    };
    let all_pure = src
        .node_outputs(nid)
        .unwrap_or(&[])
        .iter()
        .all(|&v| src.edge_fact(v).is_some_and(|f| f.purity == Purity::Pure));
    if !all_pure {
        return false;
    }
    match kind {
        NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Lambda { .. } => true,
        NodeKind::Prim(op) => matches!(
            op,
            PrimOp::Add
                | PrimOp::Sub
                | PrimOp::Mul
                | PrimOp::Neg
                | PrimOp::Abs
                | PrimOp::Eq
                | PrimOp::Ne
                | PrimOp::Lt
                | PrimOp::Le
                | PrimOp::Gt
                | PrimOp::Ge
                | PrimOp::And
                | PrimOp::Or
                | PrimOp::Not
                | PrimOp::Xor
                | PrimOp::BitAnd
                | PrimOp::BitOr
                | PrimOp::BitXor
                | PrimOp::BitNot
                | PrimOp::TupleMake
                | PrimOp::TupleGet(_)
                | PrimOp::RecordMake
                | PrimOp::RecordGet(_)
                | PrimOp::RecordWith(_)
                | PrimOp::ArrayMake
                | PrimOp::ArrayLen
                | PrimOp::ArrayPush
                | PrimOp::ArrayConcat
                | PrimOp::AtomWrap(_)
                | PrimOp::AtomTag
                | PrimOp::AtomPayload
                | PrimOp::AtomIs(_)
                | PrimOp::IsAnyAtom
        ),
        _ => false,
    }
}

pub(super) fn same_edge_type(src: &ZirModule, a: ValueId, b: ValueId) -> bool {
    match (src.edge_fact(a), src.edge_fact(b)) {
        (Some(fa), Some(fb)) => fa.ty == fb.ty,
        _ => false,
    }
}

pub(super) fn is_const_zero(consts: &FastHashMap<ValueId, ConstVal>, v: ValueId) -> bool {
    match consts.get(&v) {
        Some(ConstVal::F64(f)) => f.get() == 0.0,
        Some(ConstVal::F32(f)) => f.get() == 0.0,
        Some(ConstVal::Rat(r)) => *r == Rat::zero(),
        Some(ConstVal::Int(i)) => i.is_zero(),
        _ => false,
    }
}

pub(super) fn is_const_one(consts: &FastHashMap<ValueId, ConstVal>, v: ValueId) -> bool {
    match consts.get(&v) {
        Some(ConstVal::F64(f)) => f.get() == 1.0,
        Some(ConstVal::F32(f)) => f.get() == 1.0,
        Some(ConstVal::Rat(r)) => *r == Rat::one(),
        Some(ConstVal::Int(i)) => *i == Int::one(),
        _ => false,
    }
}

pub(super) fn any_atom_union(src: &ZirModule, vals: &[ValueId]) -> bool {
    vals.iter()
        .any(|&v| src.edge_fact(v).is_some_and(|f| has_atom_union(&f.ty)))
}

pub(super) fn has_atom_union(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Atom(_) | ZirType::Unknown => return true,
            ZirType::Union(ms) | ZirType::Tuple(ms) => stack.extend(ms.iter()),
            ZirType::Record(fs) => stack.extend(fs.iter().map(|(_, t)| t)),
            ZirType::Array(e) | ZirType::Set(e) | ZirType::Range(e) => stack.push(e),
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            _ => {}
        }
    }
    false
}
