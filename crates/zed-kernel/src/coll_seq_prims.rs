//! Sequence collection primitive evaluation (`Array*`, `Bytes*`, `RangeSlice`)
//! for the reference kernel using arena-backed persistent sequences.

use zed_num::Int;

use crate::coll_prims::{propagate_args, take_n};
use crate::error::{BuiltinAtoms, KernelError};
use crate::family::{FamilyArena, LazyFamilyNode};
use crate::term::Prim;
use crate::value::{IntRange, Value, merge_failure_atoms};

fn is_array_val(families: &FamilyArena, val: &Value) -> bool {
    match val {
        Value::Tuple(_) => true,
        Value::Lazy(fid) => families.pvec_root(*fid).is_some(),
        _ => false,
    }
}

fn is_bytes_val(families: &FamilyArena, val: &Value) -> bool {
    match val {
        Value::Bytes(_) => true,
        Value::Lazy(fid) => families.pbytes_root(*fid).is_some(),
        _ => false,
    }
}

fn as_range_ref<'a>(families: &'a FamilyArena, val: &'a Value) -> Option<&'a IntRange> {
    match val {
        Value::Range(r) => Some(r),
        Value::Lazy(fid) => match families.get(*fid) {
            Some(LazyFamilyNode::Range(r)) => Some(r),
            _ => None,
        },
        _ => None,
    }
}

fn ensure_pvec_root(
    families: &mut FamilyArena,
    mut val: Value,
    prim: Prim,
) -> Result<u32, KernelError> {
    match val {
        Value::Lazy(fid) => families
            .pvec_root(fid)
            .ok_or(KernelError::TypeMismatch { prim }),
        Value::Tuple(ref mut xs) => Ok(families.pvecs.build_from_vec(std::mem::take(xs))),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn ensure_pbytes_root(
    families: &mut FamilyArena,
    mut val: Value,
    prim: Prim,
) -> Result<u32, KernelError> {
    match val {
        Value::Lazy(fid) => families
            .pbytes_root(fid)
            .ok_or(KernelError::TypeMismatch { prim }),
        Value::Bytes(ref mut raw) => Ok(families.pbytes.build_from_vec(std::mem::take(raw))),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

pub(crate) fn eval_array_prim(
    families: &mut FamilyArena,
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
            let len = match arr {
                Value::Tuple(ref xs) => xs.len(),
                Value::Lazy(fid) => {
                    let root = families
                        .pvec_root(fid)
                        .ok_or(KernelError::TypeMismatch { prim })?;
                    families.pvecs.len(root)
                }
                _ => return Err(KernelError::TypeMismatch { prim }),
            };
            Ok(Value::Int(Int::from(
                i64::try_from(len).unwrap_or(i64::MAX),
            )))
        }
        Prim::ArrayPush => {
            let [arr, elem] = take_n::<2>(args, prim)?;
            if arr.is_atom() {
                return Ok(arr);
            }
            let root = ensure_pvec_root(families, arr, prim)?;
            let next = families.pvecs.push(root, elem);
            Ok(Value::Lazy(families.alloc_pvec(next)))
        }
        Prim::ArrayPop => {
            let [arr] = take_n::<1>(args, prim)?;
            if arr.is_atom() {
                return Ok(arr);
            }
            let root = ensure_pvec_root(families, arr, prim)?;
            match families.pvecs.pop(root) {
                Some((rest, last)) => Ok(Value::Tuple(vec![
                    Value::Lazy(families.alloc_pvec(rest)),
                    last,
                ])),
                None => Ok(Value::atom(atoms.empty)),
            }
        }
        Prim::ArraySet => eval_array_set(families, args, atoms),
        Prim::ArraySlice => eval_array_slice(families, args, atoms),
        _ => {
            let [lhs, rhs] = take_n::<2>(args, prim)?;
            if lhs.is_atom() || rhs.is_atom() {
                return propagate_args(
                    prim,
                    &[
                        (&lhs, is_array_val(families, &lhs)),
                        (&rhs, is_array_val(families, &rhs)),
                    ],
                    atoms,
                );
            }
            let lr = ensure_pvec_root(families, lhs, prim)?;
            let rr = ensure_pvec_root(families, rhs, prim)?;
            let joined = families.pvecs.concat(lr, rr);
            Ok(Value::Lazy(families.alloc_pvec(joined)))
        }
    }
}

fn eval_array_set(
    families: &mut FamilyArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::ArraySet;
    let [arr, idx, val] = take_n::<3>(args, prim)?;
    if arr.is_atom() || idx.is_atom() {
        return propagate_args(
            prim,
            &[
                (&arr, is_array_val(families, &arr)),
                (&idx, matches!(idx, Value::Int(_))),
            ],
            atoms,
        );
    }
    let Value::Int(ref i) = idx else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let root = ensure_pvec_root(families, arr, prim)?;
    let Some(pos) = int_index(i) else {
        return Ok(Value::atom(atoms.out_of_bounds));
    };
    match families.pvecs.set(root, pos, val) {
        Some(next) => Ok(Value::Lazy(families.alloc_pvec(next))),
        None => Ok(Value::atom(atoms.out_of_bounds)),
    }
}

fn eval_array_slice(
    families: &mut FamilyArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::ArraySlice;
    let [arr, start, end] = take_n::<3>(args, prim)?;
    if arr.is_atom() || start.is_atom() || end.is_atom() {
        return propagate_slice_atoms(
            prim,
            &arr,
            is_array_val(families, &arr),
            &start,
            &end,
            atoms,
        );
    }
    let (Value::Int(s), Value::Int(e)) = (&start, &end) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let root = ensure_pvec_root(families, arr, prim)?;
    let len = families.pvecs.len(root);
    let (lo, hi) = clamp_slice_bounds(s, e, len);
    let sliced = families.pvecs.slice(root, lo, hi);
    Ok(Value::Lazy(families.alloc_pvec(sliced)))
}

pub(crate) fn eval_bytes_prim(
    families: &mut FamilyArena,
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
            let len = match bs {
                Value::Bytes(ref raw) => raw.len(),
                Value::Lazy(fid) => {
                    let root = families
                        .pbytes_root(fid)
                        .ok_or(KernelError::TypeMismatch { prim })?;
                    families.pbytes.len(root)
                }
                _ => return Err(KernelError::TypeMismatch { prim }),
            };
            Ok(Value::Int(Int::from(
                i64::try_from(len).unwrap_or(i64::MAX),
            )))
        }
        Prim::BytesGet => {
            let [bs, idx] = take_n::<2>(args, prim)?;
            if bs.is_atom() || idx.is_atom() {
                return propagate_args(
                    prim,
                    &[
                        (&bs, is_bytes_val(families, &bs)),
                        (&idx, matches!(idx, Value::Int(_))),
                    ],
                    atoms,
                );
            }
            let Value::Int(ref i) = idx else {
                return Err(KernelError::TypeMismatch { prim });
            };
            let byte = match bs {
                Value::Bytes(ref raw) => int_index(i).and_then(|pos| raw.get(pos).copied()),
                Value::Lazy(fid) => {
                    let root = families
                        .pbytes_root(fid)
                        .ok_or(KernelError::TypeMismatch { prim })?;
                    int_index(i).and_then(|pos| families.pbytes.get(root, pos).copied())
                }
                _ => return Err(KernelError::TypeMismatch { prim }),
            };
            Ok(byte.map_or_else(
                || Value::atom(atoms.out_of_bounds),
                |b| Value::Int(Int::from(i64::from(b))),
            ))
        }
        Prim::BytesSlice => eval_bytes_slice(families, args, atoms),
        _ => {
            let [lhs, rhs] = take_n::<2>(args, prim)?;
            if lhs.is_atom() || rhs.is_atom() {
                return propagate_args(
                    prim,
                    &[
                        (&lhs, is_bytes_val(families, &lhs)),
                        (&rhs, is_bytes_val(families, &rhs)),
                    ],
                    atoms,
                );
            }
            let lr = ensure_pbytes_root(families, lhs, prim)?;
            let rr = ensure_pbytes_root(families, rhs, prim)?;
            let joined = families.pbytes.concat(lr, rr);
            Ok(Value::Lazy(families.alloc_pbytes(joined)))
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
        let Value::Int(ref n) = v else {
            return Err(KernelError::TypeMismatch { prim });
        };
        let Some(byte) = n.to_i64().and_then(|k| u8::try_from(k).ok()) else {
            return Ok(Value::atom(atoms.invalid));
        };
        out.push(byte);
    }
    Ok(Value::Bytes(out))
}

fn eval_bytes_slice(
    families: &mut FamilyArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::BytesSlice;
    let [bs, start, end] = take_n::<3>(args, prim)?;
    if bs.is_atom() || start.is_atom() || end.is_atom() {
        return propagate_slice_atoms(prim, &bs, is_bytes_val(families, &bs), &start, &end, atoms);
    }
    let (Value::Int(s), Value::Int(e)) = (&start, &end) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let root = ensure_pbytes_root(families, bs, prim)?;
    let len = families.pbytes.len(root);
    let (lo, hi) = clamp_slice_bounds(s, e, len);
    let sliced = families.pbytes.slice(root, lo, hi);
    Ok(Value::Lazy(families.alloc_pbytes(sliced)))
}

pub(crate) fn eval_range_get(
    families: &FamilyArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::RangeGet;
    let [rng, idx] = take_n::<2>(args, prim)?;
    if rng.is_atom() || idx.is_atom() {
        return propagate_args(
            prim,
            &[
                (&rng, as_range_ref(families, &rng).is_some()),
                (&idx, matches!(idx, Value::Int(_))),
            ],
            atoms,
        );
    }
    let (Some(r), Value::Int(i)) = (as_range_ref(families, &rng), &idx) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    if i.is_negative() {
        return Ok(Value::atom(atoms.out_of_bounds));
    }
    if let Some(len) = r.len()
        && *i >= len
    {
        return Ok(Value::atom(atoms.out_of_bounds));
    }
    Ok(Value::Int(r.start.add(i)))
}

pub(crate) fn eval_range_contains(
    families: &FamilyArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::RangeContains;
    let [rng, key] = take_n::<2>(args, prim)?;
    if rng.is_atom() || key.is_atom() {
        return propagate_args(
            prim,
            &[
                (&rng, as_range_ref(families, &rng).is_some()),
                (&key, matches!(key, Value::Int(_))),
            ],
            atoms,
        );
    }
    let (Some(r), Value::Int(k)) = (as_range_ref(families, &rng), &key) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    Ok(Value::Bool(r.contains_int(k)))
}

pub(crate) fn eval_range_slice(
    families: &FamilyArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::RangeSlice;
    let [rng, start, end] = take_n::<3>(args, prim)?;
    if rng.is_atom() || start.is_atom() || end.is_atom() {
        return propagate_slice_atoms(
            prim,
            &rng,
            as_range_ref(families, &rng).is_some(),
            &start,
            &end,
            atoms,
        );
    }
    let (Some(r), Value::Int(s), Value::Int(e)) = (as_range_ref(families, &rng), &start, &end)
    else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let zero = Int::zero();
    let mut lo = if *s < zero { zero.clone() } else { s.clone() };
    let mut hi = if *e < lo { lo.clone() } else { e.clone() };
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
