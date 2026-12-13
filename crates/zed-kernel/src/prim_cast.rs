//! Reference kernel evaluation for numeric and string type-application casts
//! (`int(x)`, `f64(x)`, `f32(x)`, `Utf8String(x)`) (`R9-04c/A1`).

#![forbid(unsafe_code)]

use zed_num::{
    CanonF32, CanonF64, f64_to_int_trunc, format_f32_canonical, format_f64_canonical,
    int_to_f32_round, int_to_f64_round, parse_f64_str, parse_int_str, rat_to_f32_round,
    rat_to_f64_round, rat_to_int_trunc, round_f64_by_format_tag, round_int_by_format_tag,
    round_rat_by_format_tag,
};

use crate::coll_prims::take_n;
use crate::error::{BuiltinAtoms, KernelError};
use crate::term::Prim;
use crate::value::{Value, merge_failure_atoms};

/// Evaluates a standalone cast primitive (`CastToInt`, `CastToF64`, `CastToF32`,
/// `CastToStr`, `CastF32ToStr`) over materialized [`Value`] arguments.
pub fn eval_prim_cast(
    prim: Prim,
    args: &[Value],
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    eval_cast_prim(prim, args.to_vec(), atoms)
}

pub(crate) fn eval_cast_prim(
    prim: Prim,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    if prim == Prim::CastFloatFormat {
        return eval_cast_float_format(args, atoms);
    }
    let [val] = take_n::<1>(args, prim)?;
    if val.is_atom() {
        return Ok(val);
    }
    match prim {
        Prim::CastToInt => eval_cast_to_int(&val, atoms),
        Prim::CastToF64 => eval_cast_to_f64(&val, atoms),
        Prim::CastToF32 => eval_cast_to_f32(&val),
        Prim::CastToStr => eval_cast_to_str(&val, false),
        Prim::CastF32ToStr => eval_cast_to_str(&val, true),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn eval_cast_float_format(args: Vec<Value>, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    let [val, fmt_val] = take_n::<2>(args, Prim::CastFloatFormat)?;
    if val.is_atom() || fmt_val.is_atom() {
        let mut found = Vec::new();
        let val_ok = matches!(val, Value::F64(_) | Value::Int(_) | Value::Rat(_));
        let fmt_ok = matches!(fmt_val, Value::Int(_));
        for (ok, v) in [(val_ok, val), (fmt_ok, fmt_val)] {
            if v.is_atom() {
                found.push(v);
            } else if !ok {
                return Err(KernelError::TypeMismatch {
                    prim: Prim::CastFloatFormat,
                });
            }
        }
        return Ok(merge_failure_atoms(found, atoms));
    }
    let Value::Int(tag_int) = &fmt_val else {
        return Err(KernelError::TypeMismatch {
            prim: Prim::CastFloatFormat,
        });
    };
    let Some(tag) = tag_int.to_i64().and_then(|v| u8::try_from(v).ok()) else {
        return Ok(Value::atom(atoms.invalid));
    };
    let rounded = match &val {
        Value::F64(f) => round_f64_by_format_tag(f.get(), tag),
        Value::Int(n) => round_int_by_format_tag(n, tag),
        Value::Rat(r) => round_rat_by_format_tag(r, tag),
        _ => {
            return Err(KernelError::TypeMismatch {
                prim: Prim::CastFloatFormat,
            });
        }
    };
    Ok(match rounded {
        Some(v) => Value::F64(CanonF64::new(v)),
        None => Value::atom(atoms.invalid),
    })
}

fn eval_cast_to_int(val: &Value, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    match val {
        Value::Int(n) => Ok(Value::Int(n.clone())),
        Value::F64(f) => {
            Ok(f64_to_int_trunc(f.get()).map_or_else(|| Value::atom(atoms.not_finite), Value::Int))
        }
        Value::Rat(r) => Ok(Value::Int(rat_to_int_trunc(r))),
        Value::Str(s) => {
            Ok(parse_int_str(s).map_or_else(|| Value::atom(atoms.invalid), Value::Int))
        }
        _ => Err(KernelError::TypeMismatch {
            prim: Prim::CastToInt,
        }),
    }
}

fn eval_cast_to_f64(val: &Value, atoms: BuiltinAtoms) -> Result<Value, KernelError> {
    match val {
        Value::F64(f) => Ok(Value::F64(CanonF64::new(f.get()))),
        Value::Int(n) => Ok(Value::F64(CanonF64::new(int_to_f64_round(n)))),
        Value::Rat(r) => Ok(Value::F64(CanonF64::new(rat_to_f64_round(r)))),
        Value::Str(s) => Ok(parse_f64_str(s).map_or_else(
            || Value::atom(atoms.invalid),
            |v| Value::F64(CanonF64::new(v)),
        )),
        _ => Err(KernelError::TypeMismatch {
            prim: Prim::CastToF64,
        }),
    }
}

fn eval_cast_to_f32(val: &Value) -> Result<Value, KernelError> {
    let f32_val = match val {
        Value::F64(f) => CanonF32::new(f.get() as f32),
        Value::Int(n) => CanonF32::new(int_to_f32_round(n)),
        Value::Rat(r) => CanonF32::new(rat_to_f32_round(r)),
        _ => {
            return Err(KernelError::TypeMismatch {
                prim: Prim::CastToF32,
            });
        }
    };
    Ok(Value::F64(CanonF64::new(f64::from(f32_val.get()))))
}

fn eval_cast_to_str(val: &Value, is_f32: bool) -> Result<Value, KernelError> {
    let prim = if is_f32 {
        Prim::CastF32ToStr
    } else {
        Prim::CastToStr
    };
    match val {
        Value::Str(s) => Ok(Value::Str(s.clone())),
        Value::Int(n) => Ok(Value::Str(n.to_string())),
        Value::Bool(b) => Ok(Value::Str(if *b { "true" } else { "false" }.to_owned())),
        Value::F64(f) => {
            let text = if is_f32 {
                format_f32_canonical(f.get() as f32)
            } else {
                format_f64_canonical(f.get())
            };
            Ok(Value::Str(text))
        }
        Value::Rat(r) => Ok(Value::Str(format!("{}/{}", r.num(), r.den()))),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_num::{Int, Rat};

    #[test]
    fn kernel_numeric_cast_prims_cover_carriers_and_non_finite() {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let i = |n: i64| Value::Int(Int::from(n));
        let f = |x: f64| Value::F64(CanonF64::new(x));

        assert_eq!(eval_prim_cast(Prim::CastToInt, &[i(9)], atoms), Ok(i(9)));
        assert_eq!(
            eval_prim_cast(Prim::CastToInt, &[f(-3.9)], atoms),
            Ok(i(-3))
        );
        assert_eq!(
            eval_prim_cast(Prim::CastToInt, &[f(f64::NAN)], atoms),
            Ok(Value::atom(atoms.not_finite))
        );
        assert_eq!(
            eval_prim_cast(Prim::CastToInt, &[f(f64::INFINITY)], atoms),
            Ok(Value::atom(atoms.not_finite))
        );
        if let Ok(r) = Rat::new(Int::from(7), Int::from(2)) {
            assert_eq!(
                eval_prim_cast(Prim::CastToInt, &[Value::Rat(r.clone())], atoms),
                Ok(i(3))
            );
            assert_eq!(
                eval_prim_cast(Prim::CastToF64, &[Value::Rat(r.clone())], atoms),
                Ok(f(3.5))
            );
            assert_eq!(
                eval_prim_cast(Prim::CastToF32, &[Value::Rat(r)], atoms),
                Ok(f(3.5))
            );
        }
        assert_eq!(eval_prim_cast(Prim::CastToF64, &[i(5)], atoms), Ok(f(5.0)));
        assert_eq!(
            eval_prim_cast(Prim::CastToF64, &[f(2.25)], atoms),
            Ok(f(2.25))
        );
        assert_eq!(eval_prim_cast(Prim::CastToF32, &[i(5)], atoms), Ok(f(5.0)));
        assert_eq!(
            eval_prim_cast(Prim::CastToF32, &[f(0.1)], atoms),
            Ok(f(f64::from(0.1_f32)))
        );
    }

    #[test]
    fn kernel_str_cast_and_error_paths_cover_atoms_and_bad_args() {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let err_a = Value::atom(atoms.div_by_zero);
        let i = |n: i64| Value::Int(Int::from(n));
        let f = |x: f64| Value::F64(CanonF64::new(x));

        if let Ok(r) = Rat::new(Int::from(7), Int::from(2)) {
            assert_eq!(
                eval_prim_cast(Prim::CastToStr, &[Value::Rat(r)], atoms),
                Ok(Value::Str("7/2".to_owned()))
            );
        }
        assert_eq!(
            eval_prim_cast(Prim::CastToStr, &[Value::Str("hi".to_owned())], atoms),
            Ok(Value::Str("hi".to_owned()))
        );
        assert_eq!(
            eval_prim_cast(Prim::CastToStr, &[i(-42)], atoms),
            Ok(Value::Str("-42".to_owned()))
        );
        assert_eq!(
            eval_prim_cast(Prim::CastToStr, &[Value::Bool(true)], atoms),
            Ok(Value::Str("true".to_owned()))
        );
        assert_eq!(
            eval_prim_cast(Prim::CastToStr, &[Value::Bool(false)], atoms),
            Ok(Value::Str("false".to_owned()))
        );
        assert_eq!(
            eval_prim_cast(Prim::CastToStr, &[f(1.5)], atoms),
            Ok(Value::Str("1.5".to_owned()))
        );
        assert_eq!(
            eval_prim_cast(Prim::CastF32ToStr, &[f(f64::from(0.1_f32))], atoms),
            Ok(Value::Str("0.1".to_owned()))
        );
        for prim in [
            Prim::CastToInt,
            Prim::CastToF64,
            Prim::CastToF32,
            Prim::CastToStr,
            Prim::CastF32ToStr,
        ] {
            assert_eq!(
                eval_prim_cast(prim, std::slice::from_ref(&err_a), atoms),
                Ok(err_a.clone())
            );
            assert!(eval_prim_cast(prim, &[], atoms).is_err());
            assert!(eval_prim_cast(prim, &[Value::Unit], atoms).is_err());
        }
        assert_eq!(
            eval_prim_cast(Prim::CastToInt, &[Value::Str("-42".to_owned())], atoms),
            Ok(i(-42))
        );
        assert_eq!(
            eval_prim_cast(Prim::CastToInt, &[Value::Str("007".to_owned())], atoms),
            Ok(i(7))
        );
        assert_eq!(
            eval_prim_cast(Prim::CastToInt, &[Value::Str("0x1F".to_owned())], atoms),
            Ok(Value::atom(atoms.invalid))
        );
        assert_eq!(
            eval_prim_cast(Prim::CastToF64, &[Value::Str("3.5".to_owned())], atoms),
            Ok(f(3.5))
        );
        assert_eq!(
            eval_prim_cast(Prim::CastToF64, &[Value::Str("bad".to_owned())], atoms),
            Ok(Value::atom(atoms.invalid))
        );
        assert!(eval_prim_cast(Prim::Add, &[i(1)], atoms).is_err());
    }

    #[test]
    fn eval_term_dispatches_cast_and_str_ext_error_paths() {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let mut arena = crate::TermArena::new();
        let bad_cast = arena.alloc(crate::Term::Prim {
            prim: Prim::CastToInt,
            args: Vec::new(),
        });
        let bad_trim = arena.alloc(crate::Term::Prim {
            prim: Prim::StrTrim,
            args: Vec::new(),
        });
        let mut env = std::collections::BTreeMap::new();
        assert!(crate::eval(&arena, bad_cast, &mut env, atoms).is_err());
        assert!(crate::eval(&arena, bad_trim, &mut env, atoms).is_err());
    }
}
