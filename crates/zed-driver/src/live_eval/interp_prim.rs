//! Canonical ZIR primitive evaluator delegating scalar arithmetic, IEEE-754
//! `totalOrder` floats, exact rationals/integers, comparisons, and failure-atom
//! propagation directly to `zed-kernel` (`design/05-08` Rule 1).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_kernel::{BuiltinAtoms, Prim, Value, eval_prim_scalar, eval_prim_str, merge_failure_atoms};
use zed_num::Int;
use zed_zir::PrimOp;

use crate::live_eval::interp_cast_str::try_eval_cast_or_str_ext;
use crate::live_eval::types::LiveEvalError;

const MAX_SHIFT_BITS: i64 = 1_048_576;

/// Evaluates one ZIR [`PrimOp`] over concrete [`Value`] operands under exact
/// `zed-kernel` semantics, pre-checking allocating operations against
/// `remaining_mem` before allocating.
pub(crate) fn eval_zir_prim(
    op: PrimOp,
    args: &[Value],
    atoms: BuiltinAtoms,
    remaining_mem: usize,
) -> Result<Value, LiveEvalError> {
    if let Some(prim) = map_scalar_prim(op, args) {
        if matches!(prim, Prim::Concat)
            && let [Value::Str(a), Value::Str(b)] = args
        {
            check_mem_budget(a.len().saturating_add(b.len()), remaining_mem)?;
        }
        return eval_prim_scalar(prim, args, atoms).map_err(|e| LiveEvalError::RuntimeError {
            reason: format!("kernel scalar prim `{op:?}` failed: {e}"),
        });
    }
    if let Some(res) = try_eval_cast_or_str_ext(op, args, atoms, remaining_mem) {
        return res;
    }
    match op {
        PrimOp::Xor => eval_bool_xor(args, atoms),
        PrimOp::Shl | PrimOp::Shr => eval_shift(op, args, atoms, remaining_mem),
        PrimOp::TupleMake | PrimOp::ArrayMake => {
            check_mem_budget(args.len().saturating_mul(24), remaining_mem)?;
            Ok(Value::Tuple(args.to_vec()))
        }
        PrimOp::TupleGet(idx) => eval_tuple_get(args, idx as usize, atoms),
        PrimOp::ArrayLen
        | PrimOp::ArrayGet
        | PrimOp::ArrayPush
        | PrimOp::ArrayPop
        | PrimOp::ArraySet => eval_array_prim(op, args, atoms, remaining_mem),
        PrimOp::RecordMake | PrimOp::RecordGet(_) | PrimOp::RecordWith(_) => {
            eval_record_prim(op, args, remaining_mem)
        }
        PrimOp::BytesMake | PrimOp::BytesLen | PrimOp::BytesGet | PrimOp::BytesConcat => {
            eval_bytes_prim(op, args, atoms, remaining_mem)
        }
        PrimOp::StrFromCodepoint
        | PrimOp::StrCharAt
        | PrimOp::StrSlice
        | PrimOp::StrByteAt
        | PrimOp::StrByteLen
        | PrimOp::StrBytes
        | PrimOp::StrFromBytes => eval_str_prim_m3(op, args, atoms, remaining_mem),
        PrimOp::AtomWrap(_)
        | PrimOp::AtomTag
        | PrimOp::AtomPayload
        | PrimOp::AtomIs(_)
        | PrimOp::IsAnyAtom => eval_atom_prim(op, args),
        _ => Err(LiveEvalError::RuntimeError {
            reason: format!("unsupported ZIR primitive `{op:?}` in live interpreter"),
        }),
    }
}

/// Estimates deterministic memory bytes held by `val` iteratively for `StageLimits::mem_limit_bytes`.
pub(super) fn estimate_value_bytes(val: &Value) -> usize {
    let mut stack = vec![val];
    let mut total = 0usize;
    while let Some(cur) = stack.pop() {
        let own = match cur {
            Value::Unit | Value::Bool(_) | Value::F64(_) => 16,
            Value::Int(n) => 16usize.saturating_add(int_bytes(n)),
            Value::Rat(r) => 32usize
                .saturating_add(int_bytes(r.num_ref()))
                .saturating_add(int_bytes(r.den_ref())),
            Value::Str(s) => 24usize.saturating_add(s.len()),
            Value::Bytes(raw) => 24usize.saturating_add(raw.len()),
            Value::Tuple(xs) => {
                for x in xs {
                    stack.push(x);
                }
                24usize.saturating_add(xs.len().saturating_mul(8))
            }
            Value::Record(fields) => {
                for v in fields.values() {
                    stack.push(v);
                }
                32usize.saturating_add(fields.len().saturating_mul(16))
            }
            Value::Atom { payload, .. } => {
                for p in payload {
                    stack.push(p);
                }
                24usize.saturating_add(payload.len().saturating_mul(8))
            }
            _ => 32,
        };
        total = total.saturating_add(own);
    }
    total
}

fn int_bytes(n: &Int) -> usize {
    if n.as_small().is_some() {
        8
    } else {
        usize::try_from(n.as_bigint().bits() / 8 + 8).unwrap_or(usize::MAX)
    }
}

fn check_mem_budget(needed: usize, remaining: usize) -> Result<(), LiveEvalError> {
    if needed > remaining {
        return Err(LiveEvalError::EvalLimitExceeded {
            reason: format!(
                "primitive allocation of {needed} bytes exceeds remaining memory limit {remaining}"
            ),
        });
    }
    Ok(())
}

fn map_scalar_prim(op: PrimOp, args: &[Value]) -> Option<Prim> {
    match op {
        PrimOp::Add => {
            if args.iter().any(|v| matches!(v, Value::Str(_))) {
                Some(Prim::Concat)
            } else {
                Some(Prim::Add)
            }
        }
        PrimOp::Sub => Some(Prim::Sub),
        PrimOp::Mul => Some(Prim::Mul),
        PrimOp::Div => {
            if args
                .iter()
                .any(|v| matches!(v, Value::F64(_) | Value::Rat(_)))
            {
                Some(Prim::FDiv)
            } else {
                Some(Prim::Div)
            }
        }
        PrimOp::Mod => Some(Prim::Mod),
        PrimOp::Neg => Some(Prim::Neg),
        PrimOp::Abs => Some(Prim::Abs),
        PrimOp::Pow => Some(Prim::Pow),
        PrimOp::Eq => Some(Prim::Eq),
        PrimOp::Ne => Some(Prim::Ne),
        PrimOp::Lt => Some(Prim::Lt),
        PrimOp::Le => Some(Prim::Le),
        PrimOp::Gt => Some(Prim::Gt),
        PrimOp::Ge => Some(Prim::Ge),
        PrimOp::And => Some(Prim::And),
        PrimOp::Or => Some(Prim::Or),
        PrimOp::Not => Some(Prim::Not),
        PrimOp::BitAnd => Some(Prim::BitAnd),
        PrimOp::BitOr => Some(Prim::BitOr),
        PrimOp::BitXor => Some(Prim::BitXor),
        PrimOp::BitNot => Some(Prim::BitNot),
        PrimOp::StrLen => Some(Prim::StrLen),
        _ => None,
    }
}

fn eval_bool_xor(args: &[Value], atoms: BuiltinAtoms) -> Result<Value, LiveEvalError> {
    let [a, b] = args else {
        return Err(bad_arity("Xor", 2, args.len()));
    };
    if let Some(atom) = propagate_pair_atoms(a, b, atoms) {
        return Ok(atom);
    }
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => Ok(Value::Bool(*x ^ *y)),
        _ => Err(bad_operand("Xor")),
    }
}

fn eval_shift(
    op: PrimOp,
    args: &[Value],
    atoms: BuiltinAtoms,
    remaining_mem: usize,
) -> Result<Value, LiveEvalError> {
    let [a, b] = args else {
        return Err(bad_arity("shift", 2, args.len()));
    };
    if let Some(atom) = propagate_pair_atoms(a, b, atoms) {
        return Ok(atom);
    }
    let (Value::Int(lhs), Value::Int(rhs)) = (a, b) else {
        return Err(bad_operand("shift"));
    };
    let Some(shift) = rhs.to_i64() else {
        return Ok(Value::atom(atoms.invalid));
    };
    if !(0..=MAX_SHIFT_BITS).contains(&shift) {
        return Ok(Value::atom(atoms.invalid));
    }
    let bits = usize::try_from(shift).unwrap_or(0);
    if matches!(op, PrimOp::Shl) && !lhs.is_zero() {
        let base_bits = lhs.as_small().map_or_else(
            || lhs.as_bigint().bits(),
            |s| u64::from(64 - s.unsigned_abs().leading_zeros()),
        );
        let total_bits = base_bits.saturating_add(bits as u64);
        let needed = usize::try_from(total_bits / 8 + 8).unwrap_or(usize::MAX);
        check_mem_budget(needed, remaining_mem)?;
    }
    let out = if matches!(op, PrimOp::Shl) {
        lhs.as_bigint() << bits
    } else {
        lhs.as_bigint() >> bits
    };
    Ok(Value::Int(Int::from_bigint(out)))
}

fn eval_tuple_get(args: &[Value], idx: usize, atoms: BuiltinAtoms) -> Result<Value, LiveEvalError> {
    let [tup] = args else {
        return Err(bad_arity("TupleGet", 1, args.len()));
    };
    if tup.is_atom() {
        return Ok(tup.clone());
    }
    let Value::Tuple(xs) = tup else {
        return Err(bad_operand("TupleGet"));
    };
    Ok(xs
        .get(idx)
        .cloned()
        .unwrap_or_else(|| Value::atom(atoms.out_of_bounds)))
}

fn eval_array_prim(
    op: PrimOp,
    args: &[Value],
    atoms: BuiltinAtoms,
    remaining_mem: usize,
) -> Result<Value, LiveEvalError> {
    match (op, args) {
        (PrimOp::ArrayLen, [v]) if v.is_atom() => Ok(v.clone()),
        (PrimOp::ArrayLen, [Value::Tuple(xs)]) => Ok(Value::Int(Int::from(
            i64::try_from(xs.len()).unwrap_or(i64::MAX),
        ))),
        (PrimOp::ArrayGet, [a, b]) => {
            if let Some(atom) = propagate_pair_atoms(a, b, atoms) {
                return Ok(atom);
            }
            let (Value::Tuple(xs), Value::Int(idx)) = (a, b) else {
                return Err(bad_operand("ArrayGet"));
            };
            let Some(i) = idx.to_i64().and_then(|v| usize::try_from(v).ok()) else {
                return Ok(Value::atom(atoms.out_of_bounds));
            };
            Ok(xs
                .get(i)
                .cloned()
                .unwrap_or_else(|| Value::atom(atoms.out_of_bounds)))
        }
        (PrimOp::ArrayPush, [a, elem]) => {
            if a.is_atom() {
                return Ok(a.clone());
            }
            let Value::Tuple(xs) = a else {
                return Err(bad_operand("ArrayPush"));
            };
            check_mem_budget(xs.len().saturating_add(1).saturating_mul(24), remaining_mem)?;
            let mut next = xs.clone();
            next.push(elem.clone());
            Ok(Value::Tuple(next))
        }
        (PrimOp::ArrayPop, [a]) => {
            if a.is_atom() {
                return Ok(a.clone());
            }
            let Value::Tuple(xs) = a else {
                return Err(bad_operand("ArrayPop"));
            };
            let Some((last, rest)) = xs.split_last() else {
                return Ok(Value::atom(atoms.empty));
            };
            Ok(Value::Tuple(vec![
                Value::Tuple(rest.to_vec()),
                last.clone(),
            ]))
        }
        (PrimOp::ArraySet, [a, idx_v, val]) => {
            if let Some(atom) = propagate_pair_atoms(a, idx_v, atoms) {
                return Ok(atom);
            }
            let (Value::Tuple(xs), Value::Int(idx)) = (a, idx_v) else {
                return Err(bad_operand("ArraySet"));
            };
            let Some(i) = idx.to_i64().and_then(|v| usize::try_from(v).ok()) else {
                return Ok(Value::atom(atoms.out_of_bounds));
            };
            if i >= xs.len() {
                return Ok(Value::atom(atoms.out_of_bounds));
            }
            check_mem_budget(xs.len().saturating_mul(24), remaining_mem)?;
            let mut next = xs.clone();
            next[i] = val.clone();
            Ok(Value::Tuple(next))
        }
        _ => Err(bad_operand("ArrayPrim")),
    }
}

fn eval_record_prim(
    op: PrimOp,
    args: &[Value],
    remaining_mem: usize,
) -> Result<Value, LiveEvalError> {
    match (op, args) {
        (PrimOp::RecordMake, pairs) if pairs.len().is_multiple_of(2) => {
            check_mem_budget((pairs.len() / 2).saturating_mul(32), remaining_mem)?;
            let mut fields = BTreeMap::new();
            for [k, v] in pairs.as_chunks::<2>().0 {
                let Value::Atom { name, .. } = k else {
                    return Err(bad_operand("RecordMake"));
                };
                fields.insert(*name, v.clone());
            }
            Ok(Value::Record(fields))
        }
        (PrimOp::RecordGet(sym), [rec]) => {
            if rec.is_atom() {
                return Ok(rec.clone());
            }
            let Value::Record(fields) = rec else {
                return Err(bad_operand("RecordGet"));
            };
            fields
                .get(&sym)
                .cloned()
                .ok_or_else(|| LiveEvalError::RuntimeError {
                    reason: format!("missing record field sym#{}", sym.0),
                })
        }
        (PrimOp::RecordWith(sym), [rec, val]) => {
            if rec.is_atom() {
                return Ok(rec.clone());
            }
            let Value::Record(fields) = rec else {
                return Err(bad_operand("RecordWith"));
            };
            check_mem_budget(
                fields.len().saturating_add(1).saturating_mul(32),
                remaining_mem,
            )?;
            let mut next = fields.clone();
            next.insert(sym, val.clone());
            Ok(Value::Record(next))
        }
        _ => Err(bad_operand("RecordPrim")),
    }
}

fn eval_bytes_prim(
    op: PrimOp,
    args: &[Value],
    atoms: BuiltinAtoms,
    remaining_mem: usize,
) -> Result<Value, LiveEvalError> {
    match (op, args) {
        (PrimOp::BytesMake, elems) => {
            check_mem_budget(elems.len(), remaining_mem)?;
            let mut out = Vec::with_capacity(elems.len());
            for elem in elems {
                if elem.is_atom() {
                    return Ok(elem.clone());
                }
                let Value::Int(n) = elem else {
                    return Err(bad_operand("BytesMake"));
                };
                let Some(byte) = n.to_i64().and_then(|v| u8::try_from(v).ok()) else {
                    return Ok(Value::atom(atoms.invalid));
                };
                out.push(byte);
            }
            Ok(Value::Bytes(out))
        }
        (PrimOp::BytesLen, [v]) if v.is_atom() => Ok(v.clone()),
        (PrimOp::BytesLen, [Value::Bytes(raw)]) => Ok(Value::Int(Int::from(
            i64::try_from(raw.len()).unwrap_or(i64::MAX),
        ))),
        (PrimOp::BytesGet, [a, b]) => {
            if let Some(atom) = propagate_pair_atoms(a, b, atoms) {
                return Ok(atom);
            }
            let (Value::Bytes(raw), Value::Int(idx)) = (a, b) else {
                return Err(bad_operand("BytesGet"));
            };
            let Some(i) = idx.to_i64().and_then(|v| usize::try_from(v).ok()) else {
                return Ok(Value::atom(atoms.out_of_bounds));
            };
            Ok(raw.get(i).map_or_else(
                || Value::atom(atoms.out_of_bounds),
                |&b| Value::Int(Int::from(i64::from(b))),
            ))
        }
        (PrimOp::BytesConcat, [a, b]) => {
            if let Some(atom) = propagate_pair_atoms(a, b, atoms) {
                return Ok(atom);
            }
            let (Value::Bytes(lhs), Value::Bytes(rhs)) = (a, b) else {
                return Err(bad_operand("BytesConcat"));
            };
            let total = lhs.len().saturating_add(rhs.len());
            check_mem_budget(total, remaining_mem)?;
            let mut out = Vec::with_capacity(total);
            out.extend_from_slice(lhs);
            out.extend_from_slice(rhs);
            Ok(Value::Bytes(out))
        }
        _ => Err(bad_operand("BytesPrim")),
    }
}

fn eval_str_prim_m3(
    op: PrimOp,
    args: &[Value],
    atoms: BuiltinAtoms,
    remaining_mem: usize,
) -> Result<Value, LiveEvalError> {
    let prim = match op {
        PrimOp::StrFromCodepoint => Prim::StrFromCodepoint,
        PrimOp::StrCharAt => Prim::StrCharAt,
        PrimOp::StrSlice => Prim::StrSlice,
        PrimOp::StrByteAt => Prim::StrByteAt,
        PrimOp::StrByteLen => Prim::StrByteLen,
        PrimOp::StrBytes => Prim::StrBytes,
        _ => Prim::StrFromBytes,
    };
    let est = match args.first() {
        Some(Value::Str(s)) if matches!(op, PrimOp::StrSlice | PrimOp::StrBytes) => s.len(),
        Some(Value::Bytes(raw)) if matches!(op, PrimOp::StrFromBytes) => raw.len(),
        _ => 0,
    };
    check_mem_budget(est, remaining_mem)?;
    eval_prim_str(prim, args, atoms).map_err(|e| LiveEvalError::RuntimeError {
        reason: format!("kernel string prim `{op:?}` failed: {e}"),
    })
}

fn eval_atom_prim(op: PrimOp, args: &[Value]) -> Result<Value, LiveEvalError> {
    match (op, args) {
        (PrimOp::AtomWrap(sym), payload) => Ok(Value::Atom {
            name: sym,
            payload: payload.to_vec(),
        }),
        (PrimOp::AtomTag, [Value::Atom { name, .. }]) => Ok(Value::atom(*name)),
        (PrimOp::AtomPayload, [Value::Atom { payload, .. }]) => Ok(match payload.as_slice() {
            [] => Value::Unit,
            [one] => one.clone(),
            many => Value::Tuple(many.to_vec()),
        }),
        (PrimOp::AtomIs(sym), [val]) => Ok(Value::Bool(
            matches!(val, Value::Atom { name, .. } if *name == sym),
        )),
        (PrimOp::IsAnyAtom, [val]) => Ok(Value::Bool(val.is_atom())),
        _ => Err(bad_operand("AtomPrim")),
    }
}

fn propagate_pair_atoms(a: &Value, b: &Value, atoms: BuiltinAtoms) -> Option<Value> {
    match (a.is_atom(), b.is_atom()) {
        (true, true) => Some(merge_failure_atoms(vec![a.clone(), b.clone()], atoms)),
        (true, false) => Some(a.clone()),
        (false, true) => Some(b.clone()),
        (false, false) => None,
    }
}

fn bad_arity(name: &str, expected: usize, got: usize) -> LiveEvalError {
    LiveEvalError::RuntimeError {
        reason: format!("primitive `{name}` expected {expected} operand(s), got {got}"),
    }
}

fn bad_operand(name: &str) -> LiveEvalError {
    LiveEvalError::RuntimeError {
        reason: format!("invalid operand type for ZIR primitive `{name}`"),
    }
}
