//! Reference kernel evaluation for `Utf8String` Unicode scalar, codepoint
//! indexing/slicing, raw byte access, and UTF-8 `Bytes` conversions
//! (`R9-04/string-char-primitives`).

#![forbid(unsafe_code)]

use zed_num::Int;

use crate::coll_prims::{propagate_args, take_n};
use crate::error::{BuiltinAtoms, KernelError};
use crate::family::FamilyArena;
use crate::term::Prim;
use crate::value::Value;

/// Evaluates a standalone `Utf8String` primitive (`StrFromCodepoint`, `StrCharAt`,
/// `StrSlice`, `StrByteAt`, `StrByteLen`, `StrBytes`, `StrFromBytes`) over
/// materialized [`Value`] arguments under canonical `zed-kernel` semantics.
pub fn eval_prim_str(
    prim: Prim,
    args: &[Value],
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let fams = FamilyArena::new();
    eval_str_prim(&fams, prim, args.to_vec(), atoms)
}

pub(crate) fn eval_str_prim(
    families: &FamilyArena,
    prim: Prim,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    match prim {
        Prim::StrFromCodepoint => eval_str_from_codepoint(args, atoms),
        Prim::StrCharAt => eval_str_char_at(args, atoms),
        Prim::StrSlice => eval_str_slice(args, atoms),
        Prim::StrByteAt => eval_str_byte_at(args, atoms),
        Prim::StrByteLen => eval_str_byte_len(args),
        Prim::StrBytes => eval_str_bytes(args),
        Prim::StrFromBytes => eval_str_from_bytes(families, args, atoms),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn eval_str_from_codepoint(args: Vec<Value>, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let prim = Prim::StrFromCodepoint;
    let [cp_val] = take_n::<1>(args, prim)?;
    if cp_val.is_atom() {
        return Ok(cp_val);
    }
    let Value::Int(ref cp) = cp_val else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let Some(ch) = cp
        .to_i64()
        .and_then(|n| u32::try_from(n).ok())
        .and_then(char::from_u32)
    else {
        return Ok(Value::atom(atoms.invalid));
    };
    Ok(Value::Str(ch.to_string()))
}

fn eval_str_char_at(args: Vec<Value>, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let prim = Prim::StrCharAt;
    let [s_val, idx_val] = take_n::<2>(args, prim)?;
    if s_val.is_atom() || idx_val.is_atom() {
        return propagate_args(
            prim,
            &[
                (&s_val, matches!(s_val, Value::Str(_))),
                (&idx_val, matches!(idx_val, Value::Int(_))),
            ],
            atoms,
        );
    }
    let (Value::Str(s), Value::Int(i)) = (&s_val, &idx_val) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let Some(pos) = i.to_i64().and_then(|n| usize::try_from(n).ok()) else {
        return Ok(Value::atom(atoms.out_of_bounds));
    };
    Ok(s.chars().nth(pos).map_or_else(
        || Value::atom(atoms.out_of_bounds),
        |ch| Value::Str(ch.to_string()),
    ))
}

fn eval_str_slice(args: Vec<Value>, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let prim = Prim::StrSlice;
    let [s_val, start_val, end_val] = take_n::<3>(args, prim)?;
    if s_val.is_atom() || start_val.is_atom() || end_val.is_atom() {
        return propagate_args(
            prim,
            &[
                (&s_val, matches!(s_val, Value::Str(_))),
                (&start_val, matches!(start_val, Value::Int(_))),
                (&end_val, matches!(end_val, Value::Int(_))),
            ],
            atoms,
        );
    }
    let (Value::Str(s), Value::Int(start), Value::Int(end)) = (&s_val, &start_val, &end_val) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let total = s.chars().count();
    let clamp = |x: &Int| -> usize {
        if x.is_negative() {
            0
        } else {
            x.to_i64()
                .and_then(|n| usize::try_from(n).ok())
                .map_or(total, |u| u.min(total))
        }
    };
    let lo = clamp(start);
    let hi = clamp(end).max(lo);
    let out: String = s.chars().skip(lo).take(hi - lo).collect();
    Ok(Value::Str(out))
}

fn eval_str_byte_at(args: Vec<Value>, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let prim = Prim::StrByteAt;
    let [s_val, idx_val] = take_n::<2>(args, prim)?;
    if s_val.is_atom() || idx_val.is_atom() {
        return propagate_args(
            prim,
            &[
                (&s_val, matches!(s_val, Value::Str(_))),
                (&idx_val, matches!(idx_val, Value::Int(_))),
            ],
            atoms,
        );
    }
    let (Value::Str(s), Value::Int(i)) = (&s_val, &idx_val) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let Some(pos) = i.to_i64().and_then(|n| usize::try_from(n).ok()) else {
        return Ok(Value::atom(atoms.out_of_bounds));
    };
    Ok(s.as_bytes().get(pos).map_or_else(
        || Value::atom(atoms.out_of_bounds),
        |&b| Value::Int(Int::from(i64::from(b))),
    ))
}

fn eval_str_byte_len(args: Vec<Value>) -> Result<Value, KernelError> {
    let prim = Prim::StrByteLen;
    let [s_val] = take_n::<1>(args, prim)?;
    if s_val.is_atom() {
        return Ok(s_val);
    }
    let Value::Str(ref s) = s_val else {
        return Err(KernelError::TypeMismatch { prim });
    };
    Ok(Value::Int(Int::from(
        i64::try_from(s.len()).unwrap_or(i64::MAX),
    )))
}

fn eval_str_bytes(args: Vec<Value>) -> Result<Value, KernelError> {
    let prim = Prim::StrBytes;
    let [s_val] = take_n::<1>(args, prim)?;
    if s_val.is_atom() {
        return Ok(s_val);
    }
    let Value::Str(ref s) = s_val else {
        return Err(KernelError::TypeMismatch { prim });
    };
    Ok(Value::Bytes(s.as_bytes().to_vec()))
}

fn eval_str_from_bytes(
    families: &FamilyArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::StrFromBytes;
    let [bs_val] = take_n::<1>(args, prim)?;
    if bs_val.is_atom() {
        return Ok(bs_val);
    }
    let raw = match &bs_val {
        Value::Bytes(raw) => raw.clone(),
        Value::Lazy(fid) => {
            let root = families
                .pbytes_root(*fid)
                .ok_or(KernelError::TypeMismatch { prim })?;
            families.pbytes.to_vec(root)
        }
        _ => return Err(KernelError::TypeMismatch { prim }),
    };
    match String::from_utf8(raw) {
        Ok(text) => Ok(Value::Str(text)),
        Err(_) => Ok(Value::atom(atoms.bad_encoding)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;

    #[test]
    fn kernel_str_codepoint_char_at_and_slice() {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let fams = FamilyArena::new();
        let err_a = Value::atom(atoms.div_by_zero);
        let i = |n: i64| Value::Int(Int::from(n));

        assert_eq!(
            eval_str_prim(&fams, Prim::StrFromCodepoint, vec![i(0x1F680)], atoms),
            Ok(Value::Str("🚀".to_owned()))
        );
        assert_eq!(
            eval_str_prim(&fams, Prim::StrFromCodepoint, vec![i(0xD800)], atoms),
            Ok(Value::atom(atoms.invalid))
        );
        assert_eq!(
            eval_str_prim(&fams, Prim::StrFromCodepoint, vec![err_a.clone()], atoms),
            Ok(err_a.clone())
        );
        assert!(
            eval_str_prim(
                &fams,
                Prim::StrFromCodepoint,
                vec![Value::Bool(true)],
                atoms
            )
            .is_err()
        );

        let s = Value::Str("aé中🚀".to_owned());
        assert_eq!(
            eval_str_prim(&fams, Prim::StrCharAt, vec![s.clone(), i(1)], atoms),
            Ok(Value::Str("é".to_owned()))
        );
        assert_eq!(
            eval_str_prim(&fams, Prim::StrCharAt, vec![s.clone(), i(-1)], atoms),
            Ok(Value::atom(atoms.out_of_bounds))
        );
        assert_eq!(
            eval_str_prim(&fams, Prim::StrCharAt, vec![s.clone(), i(4)], atoms),
            Ok(Value::atom(atoms.out_of_bounds))
        );
        assert_eq!(
            eval_str_prim(
                &fams,
                Prim::StrCharAt,
                vec![s.clone(), err_a.clone()],
                atoms
            ),
            Ok(err_a.clone())
        );
        assert!(eval_str_prim(&fams, Prim::StrCharAt, vec![i(0), i(0)], atoms).is_err());

        assert_eq!(
            eval_str_prim(&fams, Prim::StrSlice, vec![s.clone(), i(-5), i(2)], atoms),
            Ok(Value::Str("aé".to_owned()))
        );
        assert_eq!(
            eval_str_prim(&fams, Prim::StrSlice, vec![s.clone(), i(3), i(1)], atoms),
            Ok(Value::Str(String::new()))
        );
        assert_eq!(
            eval_str_prim(&fams, Prim::StrSlice, vec![s, err_a.clone(), i(2)], atoms),
            Ok(err_a)
        );
        assert!(eval_str_prim(&fams, Prim::StrSlice, vec![i(0), i(0), i(1)], atoms).is_err());
    }

    #[test]
    fn kernel_str_byte_at_len_bytes_and_from_bytes() {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let mut fams = FamilyArena::new();
        let ev = |f: &FamilyArena, p, a| eval_str_prim(f, p, a, atoms);
        let err_a = Value::atom(atoms.div_by_zero);
        let i = |n: i64| Value::Int(Int::from(n));
        let s = Value::Str("aé中🚀".to_owned());
        let raw_bs = Value::Bytes("aé中🚀".as_bytes().to_vec());

        assert_eq!(ev(&fams, Prim::StrByteAt, vec![s.clone(), i(0)]), Ok(i(97)));
        assert_eq!(
            ev(&fams, Prim::StrByteAt, vec![s.clone(), i(99)]),
            Ok(Value::atom(atoms.out_of_bounds))
        );
        assert_eq!(
            ev(&fams, Prim::StrByteAt, vec![s.clone(), i(-1)]),
            Ok(Value::atom(atoms.out_of_bounds))
        );
        assert_eq!(
            ev(&fams, Prim::StrByteAt, vec![err_a.clone(), i(0)]),
            Ok(err_a.clone())
        );
        assert!(ev(&fams, Prim::StrByteAt, vec![s.clone(), Value::Bool(false)]).is_err());

        assert_eq!(ev(&fams, Prim::StrByteLen, vec![s.clone()]), Ok(i(10)));
        assert_eq!(
            ev(&fams, Prim::StrByteLen, vec![err_a.clone()]),
            Ok(err_a.clone())
        );
        assert!(ev(&fams, Prim::StrByteLen, vec![i(0)]).is_err());

        assert_eq!(
            ev(&fams, Prim::StrBytes, vec![s.clone()]),
            Ok(raw_bs.clone())
        );
        assert_eq!(
            ev(&fams, Prim::StrBytes, vec![err_a.clone()]),
            Ok(err_a.clone())
        );
        assert!(ev(&fams, Prim::StrBytes, vec![i(0)]).is_err());

        assert_eq!(ev(&fams, Prim::StrFromBytes, vec![raw_bs]), Ok(s));
        let root = fams.pbytes.build_from_vec(b"ok".to_vec());
        let lazy_bs = Value::Lazy(fams.alloc_pbytes(root));
        assert_eq!(
            ev(&fams, Prim::StrFromBytes, vec![lazy_bs]),
            Ok(Value::Str("ok".to_owned()))
        );
        assert_eq!(
            ev(&fams, Prim::StrFromBytes, vec![Value::Bytes(vec![0xFF])]),
            Ok(Value::atom(atoms.bad_encoding))
        );
        assert_eq!(
            ev(&fams, Prim::StrFromBytes, vec![err_a.clone()]),
            Ok(err_a)
        );
        assert!(ev(&fams, Prim::StrFromBytes, vec![i(0)]).is_err());
        assert!(ev(&fams, Prim::Add, vec![]).is_err());
    }

    #[test]
    fn kernel_str_arity_atom_positions_and_bad_lazy_paths() {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let mut fams = FamilyArena::new();
        let ev = |f: &FamilyArena, p, a| eval_str_prim(f, p, a, atoms);
        let err_a = Value::atom(atoms.div_by_zero);
        let s = Value::Str("ab".to_owned());
        let i0 = Value::Int(Int::from(0));
        for prim in [
            Prim::StrFromCodepoint,
            Prim::StrCharAt,
            Prim::StrSlice,
            Prim::StrByteAt,
            Prim::StrByteLen,
            Prim::StrBytes,
            Prim::StrFromBytes,
        ] {
            assert!(ev(&fams, prim, vec![]).is_err());
        }
        assert_eq!(
            ev(&fams, Prim::StrCharAt, vec![err_a.clone(), i0.clone()]),
            Ok(err_a.clone())
        );
        assert_eq!(
            ev(
                &fams,
                Prim::StrSlice,
                vec![err_a.clone(), i0.clone(), i0.clone()]
            ),
            Ok(err_a.clone())
        );
        assert_eq!(
            ev(
                &fams,
                Prim::StrSlice,
                vec![s.clone(), i0.clone(), err_a.clone()]
            ),
            Ok(err_a.clone())
        );
        assert_eq!(
            ev(&fams, Prim::StrByteAt, vec![s, err_a.clone()]),
            Ok(err_a)
        );
        let pvec_root = fams.pvecs.build_from_vec(vec![i0]);
        let lazy_vec = Value::Lazy(fams.alloc_pvec(pvec_root));
        assert!(ev(&fams, Prim::StrFromBytes, vec![lazy_vec]).is_err());
        assert_eq!(
            eval_prim_str(Prim::StrFromCodepoint, &[Value::Int(Int::from(65))], atoms),
            Ok(Value::Str("A".to_owned()))
        );
        let huge = Value::Int(Int::from(i64::MAX).add(&Int::from(1)));
        let ab = Value::Str("ab".into());
        assert_eq!(
            eval_prim_str(
                Prim::StrSlice,
                &[ab.clone(), Value::Int(Int::from(0)), huge.clone()],
                atoms
            ),
            Ok(ab.clone())
        );
        assert_eq!(
            eval_prim_str(Prim::StrCharAt, &[ab.clone(), huge.clone()], atoms),
            Ok(Value::atom(atoms.out_of_bounds))
        );
        assert_eq!(
            eval_prim_str(Prim::StrByteAt, &[ab, huge], atoms),
            Ok(Value::atom(atoms.out_of_bounds))
        );
    }
}
