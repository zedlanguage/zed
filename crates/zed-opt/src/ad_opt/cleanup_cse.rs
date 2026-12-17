//! Region-local constant deduplication, exact constant folding, and IEEE-754-safe
//! pure common subexpression elimination for AD ZIR cleanup.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int};
use zed_zir::{ConstVal, JvpMode, PrimOp, Purity, ValueId, ZirModule, ZirType};

use crate::ad_opt::cleanup_pred::{has_atom_union, same_edge_type};

/// Bit-exact hashable key for region-local constant deduplication.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum ConstKey {
    F64(u64),
    F32(u32),
    Int(i64),
    Bool(bool),
    Atom(SymId),
    Unit,
}

impl ConstKey {
    pub(super) fn from_val(cv: &ConstVal) -> Option<Self> {
        match cv {
            ConstVal::F64(x) => Some(Self::F64(x.get().to_bits())),
            ConstVal::F32(x) => Some(Self::F32(x.get().to_bits())),
            ConstVal::Int(x) => x.to_i64().map(Self::Int),
            ConstVal::Bool(b) => Some(Self::Bool(*b)),
            ConstVal::Atom(s) => Some(Self::Atom(*s)),
            ConstVal::Unit => Some(Self::Unit),
            _ => None,
        }
    }
}

/// Key for region-local pure primitive CSE.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct CseKey {
    op_tag: u8,
    lhs: ValueId,
    rhs: ValueId,
}

#[derive(Clone, Copy)]
enum BinArith {
    Add,
    Sub,
    Mul,
    Div,
}

const UNARY_SENTINEL: ValueId = ValueId(u32::MAX);

/// Attempts exact bit-level constant folding for pure scalar primitives.
///
/// Only folds finite IEEE-754 results (never `NaN` or `±Inf`) and non-overflowing
/// checked `i64` integer operations so `StrictIeee` semantics are preserved.
pub(super) fn try_fold_const_prim(
    src: &ZirModule,
    op: PrimOp,
    ins: &[ValueId],
    out: ValueId,
    consts: &FastHashMap<ValueId, ConstVal>,
) -> Option<ConstVal> {
    if !is_pure_scalar_out(src, out) {
        return None;
    }
    let out_ty = &src.edge_facts[out.index()].ty;
    match (op, ins) {
        (PrimOp::Neg, &[x]) => fold_unary_neg(consts.get(&x)?, out_ty),
        (PrimOp::Abs, &[x]) => fold_unary_abs(consts.get(&x)?, out_ty),
        (PrimOp::Add, &[a, b]) => {
            fold_binary(BinArith::Add, consts.get(&a)?, consts.get(&b)?, out_ty)
        }
        (PrimOp::Sub, &[a, b]) => {
            fold_binary(BinArith::Sub, consts.get(&a)?, consts.get(&b)?, out_ty)
        }
        (PrimOp::Mul, &[a, b]) => {
            fold_binary(BinArith::Mul, consts.get(&a)?, consts.get(&b)?, out_ty)
        }
        (PrimOp::Div, &[a, b]) => {
            fold_binary(BinArith::Div, consts.get(&a)?, consts.get(&b)?, out_ty)
        }
        _ => None,
    }
}

/// Builds a region-local CSE key for pure scalar unary/binary primitives.
///
/// In `JvpMode::StrictIeee`, commutativity of `Add`/`Mul` is only applied when
/// at least one operand is a known finite non-`NaN` constant (or the output type
/// is `Int`/`Rat`), guaranteeing bit-exact equivalence even for `NaN` payloads.
pub(super) fn build_cse_key(
    src: &ZirModule,
    op: PrimOp,
    ins: &[ValueId],
    out: ValueId,
    mode: JvpMode,
    consts: &FastHashMap<ValueId, ConstVal>,
) -> Option<CseKey> {
    if !is_pure_scalar_out(src, out) {
        return None;
    }
    let out_ty = &src.edge_facts[out.index()].ty;
    match (op, ins) {
        (PrimOp::Neg, &[x]) => Some(CseKey {
            op_tag: 1,
            lhs: x,
            rhs: UNARY_SENTINEL,
        }),
        (PrimOp::Abs, &[x]) => Some(CseKey {
            op_tag: 2,
            lhs: x,
            rhs: UNARY_SENTINEL,
        }),
        (PrimOp::Add, &[a, b]) => {
            let (lhs, rhs) = order_commutative(a, b, out_ty, mode, consts);
            Some(CseKey {
                op_tag: 3,
                lhs,
                rhs,
            })
        }
        (PrimOp::Sub, &[a, b]) => Some(CseKey {
            op_tag: 4,
            lhs: a,
            rhs: b,
        }),
        (PrimOp::Mul, &[a, b]) => {
            let (lhs, rhs) = order_commutative(a, b, out_ty, mode, consts);
            Some(CseKey {
                op_tag: 5,
                lhs,
                rhs,
            })
        }
        (PrimOp::Div, &[a, b]) => Some(CseKey {
            op_tag: 6,
            lhs: a,
            rhs: b,
        }),
        _ => None,
    }
}

/// Checks whether `prev` is a valid CSE/constant-dedup replacement for `out`.
pub(super) fn can_reuse_val(
    src: &ZirModule,
    reg_vals: &zed_hash::FastHashSet<ValueId>,
    prev: ValueId,
    out: ValueId,
) -> bool {
    reg_vals.contains(&prev) && same_edge_type(src, prev, out)
}

fn is_pure_scalar_out(src: &ZirModule, out: ValueId) -> bool {
    src.edge_fact(out)
        .is_some_and(|f| f.purity == Purity::Pure && !has_atom_union(&f.ty))
}

fn is_known_non_nan_const(consts: &FastHashMap<ValueId, ConstVal>, v: ValueId) -> bool {
    match consts.get(&v) {
        Some(ConstVal::F64(x)) => x.get().is_finite(),
        Some(ConstVal::F32(x)) => x.get().is_finite(),
        Some(ConstVal::Int(_)) => true,
        _ => false,
    }
}

fn order_commutative(
    a: ValueId,
    b: ValueId,
    out_ty: &ZirType,
    mode: JvpMode,
    consts: &FastHashMap<ValueId, ConstVal>,
) -> (ValueId, ValueId) {
    let allow_commute = mode == JvpMode::Reals
        || matches!(out_ty, ZirType::Int | ZirType::Rat)
        || is_known_non_nan_const(consts, a)
        || is_known_non_nan_const(consts, b);
    if allow_commute && b.0 < a.0 {
        (b, a)
    } else {
        (a, b)
    }
}

fn fold_unary_neg(cv: &ConstVal, out_ty: &ZirType) -> Option<ConstVal> {
    match (cv, out_ty) {
        (ConstVal::F64(x), ZirType::F64) if x.get().is_finite() => {
            Some(ConstVal::F64(CanonF64::new(-x.get())))
        }
        (ConstVal::F32(x), ZirType::F32) if x.get().is_finite() => {
            Some(ConstVal::F32(CanonF32::new(-x.get())))
        }
        (ConstVal::Int(x), ZirType::Int) => x
            .to_i64()?
            .checked_neg()
            .map(|r| ConstVal::Int(Int::from(r))),
        _ => None,
    }
}

fn fold_unary_abs(cv: &ConstVal, out_ty: &ZirType) -> Option<ConstVal> {
    match (cv, out_ty) {
        (ConstVal::F64(x), ZirType::F64) if x.get().is_finite() => {
            Some(ConstVal::F64(CanonF64::new(x.get().abs())))
        }
        (ConstVal::F32(x), ZirType::F32) if x.get().is_finite() => {
            Some(ConstVal::F32(CanonF32::new(x.get().abs())))
        }
        (ConstVal::Int(x), ZirType::Int) => x
            .to_i64()?
            .checked_abs()
            .map(|r| ConstVal::Int(Int::from(r))),
        _ => None,
    }
}

fn fold_binary(op: BinArith, a: &ConstVal, b: &ConstVal, out_ty: &ZirType) -> Option<ConstVal> {
    match (a, b, out_ty) {
        (ConstVal::F64(x), ConstVal::F64(y), ZirType::F64) => {
            let (xv, yv) = (x.get(), y.get());
            let r = match op {
                BinArith::Add => xv + yv,
                BinArith::Sub => xv - yv,
                BinArith::Mul => xv * yv,
                BinArith::Div => xv / yv,
            };
            r.is_finite().then(|| ConstVal::F64(CanonF64::new(r)))
        }
        (ConstVal::F32(x), ConstVal::F32(y), ZirType::F32) => {
            let (xv, yv) = (x.get(), y.get());
            let r = match op {
                BinArith::Add => xv + yv,
                BinArith::Sub => xv - yv,
                BinArith::Mul => xv * yv,
                BinArith::Div => xv / yv,
            };
            r.is_finite().then(|| ConstVal::F32(CanonF32::new(r)))
        }
        (ConstVal::Int(x), ConstVal::Int(y), ZirType::Int) => {
            let (xv, yv) = (x.to_i64()?, y.to_i64()?);
            let r = match op {
                BinArith::Add => xv.checked_add(yv),
                BinArith::Sub => xv.checked_sub(yv),
                BinArith::Mul => xv.checked_mul(yv),
                BinArith::Div => (yv != 0).then(|| xv.checked_div(yv)).flatten(),
            };
            r.map(|v| ConstVal::Int(Int::from(v)))
        }
        _ => None,
    }
}
