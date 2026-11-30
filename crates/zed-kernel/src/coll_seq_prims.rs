//! Sequence collection primitive evaluation (`Array*`, `Bytes*`, `RangeSlice`)
//! for the reference kernel.

use zed_num::Int;

use crate::coll_prims::{propagate_args, take_n};
use crate::error::{BuiltinAtoms, KernelError};
use crate::term::Prim;
use crate::value::{IntRange, Value, merge_failure_atoms};

pub(crate) fn eval_array_prim(
    prim: Prim,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    match prim {
        Prim::ArrayLen => {
            let [arr] = take_n::<1>(args, prim)?;
            if arr.is_atom() {
                return Ok(arr);
            }
            let Value::Tuple(xs) = arr else {
                return Err(KernelError::TypeMismatch { prim });
            };
            Ok(Value::Int(Int::from(
                i64::try_from(xs.len()).unwrap_or(i64::MAX),
            )))
        }
        Prim::ArrayPush => {
            let [arr, elem] = take_n::<2>(args, prim)?;
            if arr.is_atom() {
                return Ok(arr);
            }
            let Value::Tuple(mut xs) = arr else {
                return Err(KernelError::TypeMismatch { prim });
            };
            xs.push(elem);
            Ok(Value::Tuple(xs))
        }
        Prim::ArrayPop => {
            let [arr] = take_n::<1>(args, prim)?;
            if arr.is_atom() {
                return Ok(arr);
            }
            let Value::Tuple(mut xs) = arr else {
                return Err(KernelError::TypeMismatch { prim });
            };
            match xs.pop() {
                Some(last) => Ok(Value::Tuple(vec![Value::Tuple(xs), last])),
                None => Ok(Value::atom(atoms.empty)),
            }
        }
        Prim::ArraySet => eval_array_set(args, atoms),
        Prim::ArraySlice => eval_array_slice(args, atoms),
        _ => {
            let [lhs, rhs] = take_n::<2>(args, prim)?;
            if lhs.is_atom() || rhs.is_atom() {
                return propagate_args(
                    prim,
                    &[
                        (&lhs, matches!(lhs, Value::Tuple(_))),
                        (&rhs, matches!(rhs, Value::Tuple(_))),
                    ],
                    atoms,
                );
            }
            let (Value::Tuple(mut a), Value::Tuple(b)) = (lhs, rhs) else {
                return Err(KernelError::TypeMismatch { prim });
            };
            a.extend(b);
            Ok(Value::Tuple(a))
        }
    }
}

fn eval_array_set(args: Vec<Value>, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let prim = Prim::ArraySet;
    let [arr, idx, val] = take_n::<3>(args, prim)?;
    if arr.is_atom() || idx.is_atom() {
        return propagate_args(
            prim,
            &[
                (&arr, matches!(arr, Value::Tuple(_))),
                (&idx, matches!(idx, Value::Int(_))),
            ],
            atoms,
        );
    }
    let (Value::Tuple(mut xs), Value::Int(i)) = (arr, idx) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let Some(slot) = int_index(&i).and_then(|pos| xs.get_mut(pos)) else {
        return Ok(Value::atom(atoms.out_of_bounds));
    };
    *slot = val;
    Ok(Value::Tuple(xs))
}

fn eval_array_slice(args: Vec<Value>, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let prim = Prim::ArraySlice;
    let [arr, start, end] = take_n::<3>(args, prim)?;
    if arr.is_atom() || start.is_atom() || end.is_atom() {
        return propagate_slice_atoms(
            prim,
            &arr,
            matches!(arr, Value::Tuple(_)),
            &start,
            &end,
            atoms,
        );
    }
    let (Value::Tuple(xs), Value::Int(s), Value::Int(e)) = (arr, start, end) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let (lo, hi) = clamp_slice_bounds(&s, &e, xs.len());
    Ok(Value::Tuple(xs[lo..hi].to_vec()))
}

pub(crate) fn eval_bytes_prim(
    prim: Prim,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    match prim {
        Prim::BytesMake => eval_bytes_make(args, atoms),
        Prim::BytesLen => {
            let [bs] = take_n::<1>(args, prim)?;
            if bs.is_atom() {
                return Ok(bs);
            }
            let Value::Bytes(raw) = bs else {
                return Err(KernelError::TypeMismatch { prim });
            };
            Ok(Value::Int(Int::from(
                i64::try_from(raw.len()).unwrap_or(i64::MAX),
            )))
        }
        Prim::BytesGet => {
            let [bs, idx] = take_n::<2>(args, prim)?;
            if bs.is_atom() || idx.is_atom() {
                return propagate_args(
                    prim,
                    &[
                        (&bs, matches!(bs, Value::Bytes(_))),
                        (&idx, matches!(idx, Value::Int(_))),
                    ],
                    atoms,
                );
            }
            let (Value::Bytes(raw), Value::Int(i)) = (bs, idx) else {
                return Err(KernelError::TypeMismatch { prim });
            };
            Ok(int_index(&i).and_then(|pos| raw.get(pos)).map_or_else(
                || Value::atom(atoms.out_of_bounds),
                |&b| Value::Int(Int::from(i64::from(b))),
            ))
        }
        Prim::BytesSlice => eval_bytes_slice(args, atoms),
        _ => {
            let [lhs, rhs] = take_n::<2>(args, prim)?;
            if lhs.is_atom() || rhs.is_atom() {
                return propagate_args(
                    prim,
                    &[
                        (&lhs, matches!(lhs, Value::Bytes(_))),
                        (&rhs, matches!(rhs, Value::Bytes(_))),
                    ],
                    atoms,
                );
            }
            let (Value::Bytes(mut a), Value::Bytes(b)) = (lhs, rhs) else {
                return Err(KernelError::TypeMismatch { prim });
            };
            a.extend_from_slice(&b);
            Ok(Value::Bytes(a))
        }
    }
}

fn eval_bytes_make(args: Vec<Value>, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let prim = Prim::BytesMake;
    let mut found_atoms = Vec::new();
    for v in &args {
        if v.is_atom() {
            found_atoms.push(v.clone());
        } else if !matches!(v, Value::Int(_)) {
            return Err(KernelError::TypeMismatch { prim });
        }
    }
    if !found_atoms.is_empty() {
        return Ok(merge_failure_atoms(found_atoms, atoms));
    }
    let mut out = Vec::with_capacity(args.len());
    for v in args {
        let Value::Int(n) = v else {
            return Err(KernelError::TypeMismatch { prim });
        };
        let Some(byte) = n.to_i64().and_then(|k| u8::try_from(k).ok()) else {
            return Ok(Value::atom(atoms.invalid));
        };
        out.push(byte);
    }
    Ok(Value::Bytes(out))
}

fn eval_bytes_slice(args: Vec<Value>, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let prim = Prim::BytesSlice;
    let [bs, start, end] = take_n::<3>(args, prim)?;
    if bs.is_atom() || start.is_atom() || end.is_atom() {
        return propagate_slice_atoms(
            prim,
            &bs,
            matches!(bs, Value::Bytes(_)),
            &start,
            &end,
            atoms,
        );
    }
    let (Value::Bytes(raw), Value::Int(s), Value::Int(e)) = (bs, start, end) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let (lo, hi) = clamp_slice_bounds(&s, &e, raw.len());
    Ok(Value::Bytes(raw[lo..hi].to_vec()))
}

pub(crate) fn eval_range_get(args: Vec<Value>, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let prim = Prim::RangeGet;
    let [rng, idx] = take_n::<2>(args, prim)?;
    if rng.is_atom() || idx.is_atom() {
        return propagate_args(
            prim,
            &[
                (&rng, matches!(rng, Value::Range(_))),
                (&idx, matches!(idx, Value::Int(_))),
            ],
            atoms,
        );
    }
    let (Value::Range(r), Value::Int(i)) = (rng, idx) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    if i.is_negative() {
        return Ok(Value::atom(atoms.out_of_bounds));
    }
    if let Some(len) = r.len()
        && i >= len
    {
        return Ok(Value::atom(atoms.out_of_bounds));
    }
    Ok(Value::Int(r.start.add(&i)))
}

pub(crate) fn eval_range_slice(
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::RangeSlice;
    let [rng, start, end] = take_n::<3>(args, prim)?;
    if rng.is_atom() || start.is_atom() || end.is_atom() {
        return propagate_slice_atoms(
            prim,
            &rng,
            matches!(rng, Value::Range(_)),
            &start,
            &end,
            atoms,
        );
    }
    let (Value::Range(r), Value::Int(s), Value::Int(e)) = (rng, start, end) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let zero = Int::zero();
    let mut lo = if s < zero { zero.clone() } else { s };
    let mut hi = if e < lo { lo.clone() } else { e };
    if let Some(len) = r.len() {
        if lo > len {
            lo = len.clone();
        }
        if hi > len {
            hi = len;
        }
    }
    Ok(Value::Range(IntRange::half_open(
        r.start.add(&lo),
        r.start.add(&hi),
    )))
}

fn int_index(i: &Int) -> Option<usize> {
    i.to_i64().and_then(|n| usize::try_from(n).ok())
}

fn propagate_slice_atoms(
    prim: Prim,
    base: &Value,
    base_ok: bool,
    start: &Value,
    end: &Value,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    propagate_args(
        prim,
        &[
            (base, base_ok),
            (start, matches!(start, Value::Int(_))),
            (end, matches!(end, Value::Int(_))),
        ],
        atoms,
    )
}

fn clamp_slice_bounds(s: &Int, e: &Int, len: usize) -> (usize, usize) {
    let clamp = |x: &Int| -> usize {
        if x.is_negative() {
            0
        } else {
            x.to_i64()
                .and_then(|n| usize::try_from(n).ok())
                .map_or(len, |u| u.min(len))
        }
    };
    let lo = clamp(s);
    let hi = clamp(e).max(lo);
    (lo, hi)
}
