//! Pure-node DCE eligibility, type-equality, IEEE-754 zero/one/finite constant,
//! record-key, and atom-union predicates for [`super::cleanup::optimize_ad_module`].

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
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

/// Returns `true` iff `v` is `+0.0` (strictly non-negative sign bit), `0/1`, or `0`.
pub(super) fn is_const_pos_zero(consts: &FastHashMap<ValueId, ConstVal>, v: ValueId) -> bool {
    match consts.get(&v) {
        Some(ConstVal::F64(f)) => f.get() == 0.0 && !f.get().is_sign_negative(),
        Some(ConstVal::F32(f)) => f.get() == 0.0 && !f.get().is_sign_negative(),
        Some(ConstVal::Rat(r)) => *r == Rat::zero(),
        Some(ConstVal::Int(i)) => i.is_zero(),
        _ => false,
    }
}

/// Returns `true` iff `v` is IEEE-754 `-0.0` (`f64` or `f32`).
pub(super) fn is_const_neg_zero(consts: &FastHashMap<ValueId, ConstVal>, v: ValueId) -> bool {
    match consts.get(&v) {
        Some(ConstVal::F64(f)) => f.get() == 0.0 && f.get().is_sign_negative(),
        Some(ConstVal::F32(f)) => f.get() == 0.0 && f.get().is_sign_negative(),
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

/// Returns `true` iff `v` is `-1.0`, `-1.0f32`, `-1/1`, or `-1`.
pub(super) fn is_const_neg_one(consts: &FastHashMap<ValueId, ConstVal>, v: ValueId) -> bool {
    match consts.get(&v) {
        Some(ConstVal::F64(f)) => f.get() == -1.0,
        Some(ConstVal::F32(f)) => f.get() == -1.0,
        Some(ConstVal::Rat(r)) => *r == Rat::one().neg(),
        Some(ConstVal::Int(i)) => *i == Int::one().neg(),
        _ => false,
    }
}

/// Returns `true` iff `v` is exact `2.0`, `2.0f32`, or `2` (bit-exact `2*x == x+x`).
pub(super) fn is_const_two(consts: &FastHashMap<ValueId, ConstVal>, v: ValueId) -> bool {
    match consts.get(&v) {
        Some(ConstVal::F64(f)) => f.get() == 2.0,
        Some(ConstVal::F32(f)) => f.get() == 2.0,
        Some(ConstVal::Int(i)) => i.to_i64() == Some(2),
        Some(ConstVal::Rat(r)) => r.num().to_i64() == Some(2) && r.den().to_i64() == Some(1),
        _ => false,
    }
}

/// Returns `true` iff `cv` is provably not IEEE-754 `-0.0`.
pub(super) fn is_const_non_neg_zero(cv: &ConstVal) -> bool {
    match cv {
        ConstVal::F64(f) => !(f.get() == 0.0 && f.get().is_sign_negative()),
        ConstVal::F32(f) => !(f.get() == 0.0 && f.get().is_sign_negative()),
        ConstVal::Rat(_) | ConstVal::Int(_) => true,
        _ => false,
    }
}

/// Returns `true` iff `cv` is finite and non-negative (`!is_sign_negative()` for floats).
pub(super) fn is_const_finite_nonneg(cv: &ConstVal) -> bool {
    match cv {
        ConstVal::F64(f) => f.get().is_finite() && !f.get().is_sign_negative(),
        ConstVal::F32(f) => f.get().is_finite() && !f.get().is_sign_negative(),
        ConstVal::Rat(r) => !r.is_negative(),
        ConstVal::Int(i) => !i.is_negative(),
        _ => false,
    }
}

/// Extracts the constant atom key [`SymId`] of a `RecordMake` key operand.
pub(super) fn extract_record_key_sym(
    src: &ZirModule,
    consts: &FastHashMap<ValueId, ConstVal>,
    v: ValueId,
) -> Option<SymId> {
    if let Some(ConstVal::Atom(s)) = consts.get(&v) {
        return Some(*s);
    }
    if let Some(ZirType::Atom(Some(s))) = src.edge_fact(v).map(|f| &f.ty) {
        return Some(*s);
    }
    None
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
