//! Scalar, tuple, array, and map `PrimOp` evaluation helpers for [`super`].

use std::collections::BTreeMap;

use crate::ir::PrimOp;
use crate::patch_validate::PatchPlanError;

use super::fn_vm::InterpAtomMap;
use super::{VmVal, eval_err};

pub(super) fn eval_prim(
    op: PrimOp,
    args: &[VmVal],
    atom_map: &InterpAtomMap,
) -> Result<VmVal, PatchPlanError> {
    match (op, args) {
        (PrimOp::Add, [VmVal::Int(a), VmVal::Int(b)]) => Ok(a
            .checked_add(*b)
            .map_or(VmVal::Atom(atom_map.overflow_sym), VmVal::Int)),
        (PrimOp::Sub, [VmVal::Int(a), VmVal::Int(b)]) => Ok(a
            .checked_sub(*b)
            .map_or(VmVal::Atom(atom_map.overflow_sym), VmVal::Int)),
        (PrimOp::Mul, [VmVal::Int(a), VmVal::Int(b)]) => Ok(a
            .checked_mul(*b)
            .map_or(VmVal::Atom(atom_map.overflow_sym), VmVal::Int)),
        (PrimOp::Div, [VmVal::Int(a), VmVal::Int(b)]) => {
            if *b == 0 {
                return Err(eval_err("division by zero in patch VM"));
            }
            Ok(a.checked_div_euclid(*b)
                .map_or(VmVal::Atom(atom_map.overflow_sym), VmVal::Int))
        }
        (PrimOp::Mod, [VmVal::Int(a), VmVal::Int(b)]) => {
            if *b == 0 {
                return Err(eval_err("modulo by zero in patch VM"));
            }
            Ok(a.checked_rem_euclid(*b)
                .map_or(VmVal::Atom(atom_map.overflow_sym), VmVal::Int))
        }
        (PrimOp::Neg, [VmVal::Int(a)]) => Ok(a
            .checked_neg()
            .map_or(VmVal::Atom(atom_map.overflow_sym), VmVal::Int)),
        (PrimOp::Eq, [VmVal::Int(a), VmVal::Int(b)]) => Ok(VmVal::Bool(a == b)),
        (PrimOp::Ne, [VmVal::Int(a), VmVal::Int(b)]) => Ok(VmVal::Bool(a != b)),
        (PrimOp::Lt, [VmVal::Int(a), VmVal::Int(b)]) => Ok(VmVal::Bool(a < b)),
        (PrimOp::Le, [VmVal::Int(a), VmVal::Int(b)]) => Ok(VmVal::Bool(a <= b)),
        (PrimOp::Gt, [VmVal::Int(a), VmVal::Int(b)]) => Ok(VmVal::Bool(a > b)),
        (PrimOp::Ge, [VmVal::Int(a), VmVal::Int(b)]) => Ok(VmVal::Bool(a >= b)),
        (PrimOp::And, [VmVal::Bool(a), VmVal::Bool(b)]) => Ok(VmVal::Bool(*a && *b)),
        (PrimOp::Or, [VmVal::Bool(a), VmVal::Bool(b)]) => Ok(VmVal::Bool(*a || *b)),
        (PrimOp::Not, [VmVal::Bool(a)]) => Ok(VmVal::Bool(!*a)),
        (PrimOp::IsAnyAtom, [v]) => Ok(VmVal::Bool(matches!(v, VmVal::Atom(_)))),
        (PrimOp::AtomIs(sym), [v]) => Ok(VmVal::Bool(matches!(v, VmVal::Atom(s) if *s == sym))),
        (PrimOp::TupleMake, _) => Ok(VmVal::Tuple(args.to_vec())),
        (PrimOp::TupleGet(idx), [VmVal::Tuple(xs)]) => xs
            .get(idx as usize)
            .cloned()
            .ok_or(eval_err("TupleGet index out of bounds")),
        _ => eval_coll_prim(op, args),
    }
}

fn eval_coll_prim(op: PrimOp, args: &[VmVal]) -> Result<VmVal, PatchPlanError> {
    match (op, args) {
        (PrimOp::ArrayMake, _) => Ok(VmVal::Array(args.to_vec())),
        (PrimOp::ArrayLen, [VmVal::Array(xs)]) => Ok(VmVal::Int(xs.len() as i64)),
        (PrimOp::ArrayGet, [VmVal::Array(xs), VmVal::Int(i)]) => usize::try_from(*i)
            .ok()
            .and_then(|idx| xs.get(idx))
            .cloned()
            .ok_or(eval_err("ArrayGet out of bounds")),
        (PrimOp::ArraySet, [VmVal::Array(xs), VmVal::Int(i), val]) => {
            let mut out = xs.clone();
            let slot = usize::try_from(*i)
                .ok()
                .and_then(|idx| out.get_mut(idx))
                .ok_or(eval_err("ArraySet out of bounds"))?;
            *slot = val.clone();
            Ok(VmVal::Array(out))
        }
        (PrimOp::ArrayPush, [VmVal::Array(xs), val]) => {
            let mut out = xs.clone();
            out.push(val.clone());
            Ok(VmVal::Array(out))
        }
        (PrimOp::ArrayConcat, [VmVal::Array(a), VmVal::Array(b)]) => {
            let mut out = a.clone();
            out.extend_from_slice(b);
            Ok(VmVal::Array(out))
        }
        (PrimOp::ArraySlice, [VmVal::Array(xs), VmVal::Int(lo), VmVal::Int(hi)]) => {
            let slice = usize::try_from(*lo)
                .ok()
                .zip(usize::try_from(*hi).ok())
                .and_then(|(l, h)| xs.get(l..h))
                .ok_or(eval_err("ArraySlice out of bounds"))?;
            Ok(VmVal::Array(slice.to_vec()))
        }
        (PrimOp::MapMake, []) => Ok(VmVal::Map(BTreeMap::new())),
        (PrimOp::MapContains, [VmVal::Map(m), VmVal::Int(k)]) => Ok(VmVal::Bool(m.contains_key(k))),
        (PrimOp::MapGet, [VmVal::Map(m), VmVal::Int(k)]) => {
            m.get(k).cloned().ok_or(eval_err("MapGet key missing"))
        }
        (PrimOp::MapSet, [VmVal::Map(m), VmVal::Int(k), val]) => {
            let mut out = m.clone();
            out.insert(*k, val.clone());
            Ok(VmVal::Map(out))
        }
        (PrimOp::MapRemove, [VmVal::Map(m), VmVal::Int(k)]) => {
            let mut out = m.clone();
            out.remove(k);
            Ok(VmVal::Map(out))
        }
        _ => Err(eval_err("unsupported PrimOp or operand types in patch VM")),
    }
}
