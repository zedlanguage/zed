//! Scalar primitive evaluation, Zed-strict `f64 ^ int` wrapper over
//! [`zed_num::float_pow_int`], and strict carrier validation for failure-atom
//! propagation.

use zed_num::{CanonF64, DEFAULT_POW_MAX_BITS, Int, NumError, Rat, float_pow_int};

use crate::error::{BuiltinAtoms, KernelError};
use crate::term::Prim;
use crate::value::{
    SurfaceOrdering, Value, ieee_order, merge_failure_atoms, surface_max, surface_min,
    try_surface_eq,
};

/// Returns `true` for unary primitives dispatched via `Frame::Prim1` with zero `Vec` arg buffer.
pub(crate) const fn is_fast_unary_scalar(prim: Prim) -> bool {
    matches!(
        prim,
        Prim::Neg | Prim::Abs | Prim::Not | Prim::BitNot | Prim::StrLen | Prim::PathLen
    )
}

/// Returns `true` for binary primitives dispatched via `Frame::Prim2Lhs`/`Prim2Rhs`.
pub(crate) const fn is_fast_binary_scalar(prim: Prim) -> bool {
    matches!(
        prim,
        Prim::Add
            | Prim::Sub
            | Prim::Mul
            | Prim::Div
            | Prim::Mod
            | Prim::FDiv
            | Prim::Pow
            | Prim::Min
            | Prim::Max
            | Prim::And
            | Prim::Or
            | Prim::BitAnd
            | Prim::BitOr
            | Prim::BitXor
            | Prim::Concat
            | Prim::Eq
            | Prim::Ne
            | Prim::Lt
            | Prim::Le
            | Prim::Gt
            | Prim::Ge
            | Prim::IsAtom
            | Prim::TupleGet
            | Prim::PathGet
    )
}

/// Homogeneous value carrier recognized by built-in binary primitives and folds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum CarrierKind {
    Int,
    Rat,
    F64,
    Bool,
    Str,
    NumericTuple(Vec<CarrierKind>),
}

/// Validates that a non-atom value belongs to a legal carrier for `prim`.
pub(crate) fn validate_prim_carrier(prim: Prim, val: &Value) -> Result<CarrierKind, KernelError> {
    match (prim, val) {
        (Prim::Add | Prim::Sub | Prim::Mul, Value::Int(_)) => Ok(CarrierKind::Int),
        (Prim::Add | Prim::Sub | Prim::Mul, Value::Rat(_)) => Ok(CarrierKind::Rat),
        (Prim::Add | Prim::Sub | Prim::Mul, Value::F64(_)) => Ok(CarrierKind::F64),
        (Prim::FDiv, Value::Rat(_)) => Ok(CarrierKind::Rat),
        (Prim::FDiv, Value::F64(_)) => Ok(CarrierKind::F64),
        (Prim::Div | Prim::Mod | Prim::BitAnd | Prim::BitOr | Prim::BitXor, Value::Int(_)) => {
            Ok(CarrierKind::Int)
        }
        (Prim::Min | Prim::Max, Value::Int(_)) => Ok(CarrierKind::Int),
        (Prim::Min | Prim::Max, Value::Rat(_)) => Ok(CarrierKind::Rat),
        (Prim::Min | Prim::Max, Value::F64(_)) => Ok(CarrierKind::F64),
        (Prim::Min | Prim::Max, Value::Tuple(xs)) => validate_numeric_tuple_carrier(prim, xs),
        (Prim::And | Prim::Or, Value::Bool(_)) => Ok(CarrierKind::Bool),
        (Prim::Concat, Value::Str(_)) => Ok(CarrierKind::Str),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

/// Iteratively computes and validates the exact numeric carrier shape of a
/// (possibly nested) tuple for `Min`/`Max` so invalid elements never get
/// swallowed behind a sibling failure atom.
fn validate_numeric_tuple_carrier(prim: Prim, items: &[Value]) -> Result<CarrierKind, KernelError> {
    struct Frame<'a> {
        iter: std::slice::Iter<'a, Value>,
        out: Vec<CarrierKind>,
    }
    let mut stack = vec![Frame {
        iter: items.iter(),
        out: Vec::with_capacity(items.len()),
    }];
    loop {
        let Some(top) = stack.last_mut() else {
            return Ok(CarrierKind::NumericTuple(Vec::new()));
        };
        if let Some(next) = top.iter.next() {
            match next {
                Value::Int(_) => top.out.push(CarrierKind::Int),
                Value::Rat(_) => top.out.push(CarrierKind::Rat),
                Value::F64(_) => top.out.push(CarrierKind::F64),
                Value::Tuple(sub) => stack.push(Frame {
                    iter: sub.iter(),
                    out: Vec::with_capacity(sub.len()),
                }),
                _ => return Err(KernelError::TypeMismatch { prim }),
            }
        } else if let Some(done) = stack.pop() {
            let kind = CarrierKind::NumericTuple(done.out);
            if let Some(parent) = stack.last_mut() {
                parent.out.push(kind);
            } else {
                return Ok(kind);
            }
        }
    }
}

/// Accurate Zed-strict `f64 ^ int` delegating to [`zed_num::float_pow_int`]
/// while enforcing NaN propagation even at exponent 0 (`NaN ^ 0 == NaN`).
#[must_use]
pub fn f64_pow_int(base: f64, exp: &Int) -> CanonF64 {
    if base.is_nan() {
        return CanonF64::new(f64::NAN);
    }
    CanonF64::new(float_pow_int(base, exp))
}

/// Evaluates a scalar (non-family) primitive on evaluated arguments.
///
/// Validates non-atom argument kinds before propagating failure atoms so
/// invalid sibling operands always report [`KernelError::TypeMismatch`].
pub fn eval_prim_scalar(
    prim: Prim,
    args: &[Value],
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    match prim {
        Prim::Eq => match args {
            [a, b] => {
                let eq = try_surface_eq(a, b).ok_or(KernelError::TypeMismatch { prim })?;
                Ok(Value::Bool(eq))
            }
            _ => Err(KernelError::TypeMismatch { prim }),
        },
        Prim::Ne => match args {
            [a, b] => {
                let eq = try_surface_eq(a, b).ok_or(KernelError::TypeMismatch { prim })?;
                Ok(Value::Bool(!eq))
            }
            _ => Err(KernelError::TypeMismatch { prim }),
        },
        Prim::IsAtom => match args {
            [Value::Atom { name, .. }, Value::Atom { name: tag, .. }] => {
                Ok(Value::Bool(name == tag))
            }
            [_, Value::Atom { .. }] => Ok(Value::Bool(false)),
            _ => Err(KernelError::TypeMismatch { prim }),
        },
        Prim::Neg | Prim::Abs | Prim::Not | Prim::BitNot | Prim::StrLen | Prim::PathLen => {
            eval_unary_prim(prim, args)
        }
        Prim::Add
        | Prim::Sub
        | Prim::Mul
        | Prim::Div
        | Prim::Mod
        | Prim::FDiv
        | Prim::Pow
        | Prim::Min
        | Prim::Max
        | Prim::And
        | Prim::Or
        | Prim::BitAnd
        | Prim::BitOr
        | Prim::BitXor
        | Prim::Concat
        | Prim::Lt
        | Prim::Le
        | Prim::Gt
        | Prim::Ge
        | Prim::TupleGet
        | Prim::PathGet => eval_binary_prim(prim, args, atoms),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn eval_unary_prim(prim: Prim, args: &[Value]) -> Result<Value, KernelError> {
    let [arg] = args else {
        return Err(KernelError::TypeMismatch { prim });
    };
    eval_unary_prim_val(prim, arg)
}

pub(crate) fn eval_unary_prim_val(prim: Prim, arg: &Value) -> Result<Value, KernelError> {
    if arg.is_atom() {
        return Ok(arg.clone());
    }
    match (prim, arg) {
        (Prim::Neg, Value::Int(a)) => Ok(Value::Int(a.neg())),
        (Prim::Neg, Value::Rat(a)) => Ok(Value::Rat(a.neg())),
        (Prim::Neg, Value::F64(a)) => Ok(Value::F64(CanonF64::new(-a.get()))),
        (Prim::Abs, Value::Int(a)) => Ok(Value::Int(a.abs())),
        (Prim::Abs, Value::Rat(a)) => Ok(Value::Rat(a.abs())),
        (Prim::Abs, Value::F64(a)) => Ok(Value::F64(CanonF64::new(a.get().abs()))),
        (Prim::Not, Value::Bool(b)) => Ok(Value::Bool(!b)),
        (Prim::BitNot, Value::Int(a)) => Ok(Value::Int(
            a.to_i64()
                .map_or_else(|| Int::from_bigint(!a.as_bigint()), |x| Int::from(!x)),
        )),
        (Prim::StrLen, Value::Str(s)) => {
            let n = i64::try_from(s.chars().count()).unwrap_or(i64::MAX);
            Ok(Value::Int(Int::from(n)))
        }
        (Prim::PathLen, Value::KeyPath(p) | Value::Tuple(p)) => {
            let n = i64::try_from(p.len()).unwrap_or(i64::MAX);
            Ok(Value::Int(Int::from(n)))
        }
        (Prim::PathLen, _) => Ok(Value::Int(Int::one())),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn eval_binary_prim(prim: Prim, args: &[Value], atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let [lhs, rhs] = args else {
        return Err(KernelError::TypeMismatch { prim });
    };
    eval_binary_prim_vals(prim, lhs, rhs, atoms)
}

pub(crate) fn eval_binary_prim_vals(
    prim: Prim,
    lhs: &Value,
    rhs: &Value,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    if prim == Prim::IsAtom {
        return match (lhs, rhs) {
            (Value::Atom { name, .. }, Value::Atom { name: tag, .. }) => {
                Ok(Value::Bool(name == tag))
            }
            (_, Value::Atom { .. }) => Ok(Value::Bool(false)),
            _ => Err(KernelError::TypeMismatch { prim }),
        };
    }
    if lhs.is_atom() || rhs.is_atom() {
        return propagate_binary_atoms(prim, lhs, rhs, atoms);
    }
    match prim {
        Prim::Add | Prim::Sub | Prim::Mul | Prim::Div | Prim::Mod | Prim::FDiv | Prim::Pow => {
            eval_arith_prim(prim, lhs, rhs, atoms)
        }
        Prim::Min => surface_min(lhs, rhs).ok_or(KernelError::TypeMismatch { prim }),
        Prim::Max => surface_max(lhs, rhs).ok_or(KernelError::TypeMismatch { prim }),
        Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge => eval_order_cmp(prim, lhs, rhs),
        _ => eval_misc_binary_prim(prim, lhs, rhs, atoms),
    }
}

fn eval_arith_prim(
    prim: Prim,
    lhs: &Value,
    rhs: &Value,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    match (prim, lhs, rhs) {
        (Prim::Add, Value::Int(a), Value::Int(b)) => Ok(Value::Int(a.add(b))),
        (Prim::Add, Value::Rat(a), Value::Rat(b)) => Ok(Value::Rat(a.add(b))),
        (Prim::Add, Value::F64(a), Value::F64(b)) => {
            Ok(Value::F64(CanonF64::new(a.get() + b.get())))
        }
        (Prim::Sub, Value::Int(a), Value::Int(b)) => Ok(Value::Int(a.sub(b))),
        (Prim::Sub, Value::Rat(a), Value::Rat(b)) => Ok(Value::Rat(a.sub(b))),
        (Prim::Sub, Value::F64(a), Value::F64(b)) => {
            Ok(Value::F64(CanonF64::new(a.get() - b.get())))
        }
        (Prim::Mul, Value::Int(a), Value::Int(b)) => Ok(Value::Int(a.mul(b))),
        (Prim::Mul, Value::Rat(a), Value::Rat(b)) => Ok(Value::Rat(a.mul(b))),
        (Prim::Mul, Value::F64(a), Value::F64(b)) => {
            Ok(Value::F64(CanonF64::new(a.get() * b.get())))
        }
        (Prim::Div, Value::Int(a), Value::Int(b)) => match a.div_euclid(b) {
            Ok(q) => Ok(Value::Int(q)),
            Err(_) => Ok(Value::atom(atoms.div_by_zero)),
        },
        (Prim::Mod, Value::Int(a), Value::Int(b)) => match a.rem_positive(b) {
            Ok(r) => Ok(Value::Int(r)),
            Err(_) => Ok(Value::atom(atoms.div_by_zero)),
        },
        (Prim::FDiv, Value::Rat(a), Value::Rat(b)) => match Rat::div(a, b) {
            Ok(q) => Ok(Value::Rat(q)),
            Err(_) => Ok(Value::atom(atoms.div_by_zero)),
        },
        (Prim::FDiv, Value::F64(a), Value::F64(b)) => {
            Ok(Value::F64(CanonF64::new(a.get() / b.get())))
        }
        (Prim::Pow, Value::Int(a), Value::Int(b)) => match a.pow_checked(b, DEFAULT_POW_MAX_BITS) {
            Ok(p) => Ok(Value::Int(p)),
            Err(NumError::NegativeExponent) => Ok(Value::atom(atoms.invalid)),
            Err(_) => Err(KernelError::ExponentOverflow),
        },
        (Prim::Pow, Value::Rat(a), Value::Int(b)) => match a.pow_checked(b, DEFAULT_POW_MAX_BITS) {
            Ok(p) => Ok(Value::Rat(p)),
            Err(NumError::DivisionByZero) => Ok(Value::atom(atoms.div_by_zero)),
            Err(_) => Err(KernelError::ExponentOverflow),
        },
        (Prim::Pow, Value::F64(a), Value::Int(b)) => Ok(Value::F64(f64_pow_int(a.get(), b))),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn eval_misc_binary_prim(
    prim: Prim,
    lhs: &Value,
    rhs: &Value,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    match (prim, lhs, rhs) {
        (Prim::And, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(*a && *b)),
        (Prim::Or, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(*a || *b)),
        (Prim::BitAnd, Value::Int(a), Value::Int(b)) => {
            Ok(Value::Int(match (a.to_i64(), b.to_i64()) {
                (Some(x), Some(y)) => Int::from(x & y),
                _ => Int::from_bigint(a.as_bigint() & b.as_bigint()),
            }))
        }
        (Prim::BitOr, Value::Int(a), Value::Int(b)) => {
            Ok(Value::Int(match (a.to_i64(), b.to_i64()) {
                (Some(x), Some(y)) => Int::from(x | y),
                _ => Int::from_bigint(a.as_bigint() | b.as_bigint()),
            }))
        }
        (Prim::BitXor, Value::Int(a), Value::Int(b)) => {
            Ok(Value::Int(match (a.to_i64(), b.to_i64()) {
                (Some(x), Some(y)) => Int::from(x ^ y),
                _ => Int::from_bigint(a.as_bigint() ^ b.as_bigint()),
            }))
        }
        (Prim::Concat, Value::Str(a), Value::Str(b)) => Ok(Value::Str(format!("{a}{b}"))),
        (Prim::TupleGet, Value::Tuple(xs), Value::Int(idx)) => {
            let Some(i) = idx.to_i64().and_then(|v| usize::try_from(v).ok()) else {
                return Ok(Value::atom(atoms.out_of_bounds));
            };
            Ok(xs
                .get(i)
                .cloned()
                .unwrap_or_else(|| Value::atom(atoms.out_of_bounds)))
        }
        (Prim::PathGet, Value::KeyPath(xs), Value::Int(idx)) => {
            let Some(i) = idx.to_i64().and_then(|v| usize::try_from(v).ok()) else {
                return Ok(Value::UnboundKey);
            };
            Ok(xs.get(i).cloned().unwrap_or(Value::UnboundKey))
        }
        (Prim::PathGet, single, Value::Int(idx)) => {
            if idx.is_zero() {
                Ok(single.clone())
            } else {
                Ok(Value::UnboundKey)
            }
        }
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn propagate_binary_atoms(
    prim: Prim,
    lhs: &Value,
    rhs: &Value,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let mut found = Vec::new();
    for (idx, val) in [(0usize, lhs), (1usize, rhs)] {
        if val.is_atom() {
            found.push(val.clone());
        } else {
            validate_binary_arg_for_atom_propagation(prim, idx, val)?;
        }
    }
    Ok(merge_failure_atoms(found, atoms))
}

fn validate_binary_arg_for_atom_propagation(
    prim: Prim,
    arg_idx: usize,
    val: &Value,
) -> Result<(), KernelError> {
    match prim {
        Prim::Add
        | Prim::Sub
        | Prim::Mul
        | Prim::Div
        | Prim::Mod
        | Prim::FDiv
        | Prim::Min
        | Prim::Max
        | Prim::And
        | Prim::Or
        | Prim::BitAnd
        | Prim::BitOr
        | Prim::BitXor
        | Prim::Concat => {
            let _ = validate_prim_carrier(prim, val)?;
            Ok(())
        }
        Prim::Pow => match (arg_idx, val) {
            (0, Value::Int(_) | Value::Rat(_) | Value::F64(_)) | (1, Value::Int(_)) => Ok(()),
            _ => Err(KernelError::TypeMismatch { prim }),
        },
        Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge => {
            if is_orderable_carrier(val) {
                Ok(())
            } else {
                Err(KernelError::TypeMismatch { prim })
            }
        }
        Prim::TupleGet => match (arg_idx, val) {
            (0, Value::Tuple(_)) | (1, Value::Int(_)) => Ok(()),
            _ => Err(KernelError::TypeMismatch { prim }),
        },
        Prim::PathGet => match (arg_idx, val) {
            (0, _) | (1, Value::Int(_)) => Ok(()),
            _ => Err(KernelError::TypeMismatch { prim }),
        },
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn is_orderable_carrier(val: &Value) -> bool {
    if !matches!(val, Value::Tuple(_)) {
        return matches!(
            val,
            Value::Int(_)
                | Value::Rat(_)
                | Value::F64(_)
                | Value::Bool(_)
                | Value::Str(_)
                | Value::Bytes(_)
        );
    }
    let mut stack = vec![val];
    while let Some(v) = stack.pop() {
        match v {
            Value::Int(_)
            | Value::Rat(_)
            | Value::F64(_)
            | Value::Bool(_)
            | Value::Str(_)
            | Value::Bytes(_) => {}
            Value::Tuple(items) => stack.extend(items.iter()),
            _ => return false,
        }
    }
    true
}

fn eval_order_cmp(prim: Prim, lhs: &Value, rhs: &Value) -> Result<Value, KernelError> {
    let ord = ieee_order(lhs, rhs).ok_or(KernelError::TypeMismatch { prim })?;
    let res = match (prim, ord) {
        (_, SurfaceOrdering::UnorderedNan { .. }) => false,
        (Prim::Lt, SurfaceOrdering::Less) => true,
        (Prim::Le, SurfaceOrdering::Less | SurfaceOrdering::Equal) => true,
        (Prim::Gt, SurfaceOrdering::Greater) => true,
        (Prim::Ge, SurfaceOrdering::Greater | SurfaceOrdering::Equal) => true,
        (Prim::Lt | Prim::Le | Prim::Gt | Prim::Ge, _) => false,
        _ => return Err(KernelError::TypeMismatch { prim }),
    };
    Ok(Value::Bool(res))
}
