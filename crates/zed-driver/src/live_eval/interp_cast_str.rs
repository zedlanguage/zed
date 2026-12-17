//! Canonical M3 live-interpreter evaluation for `R9-04c` numeric/string casts
//! (`A1`: `CastToInt`, `CastToF64`, `CastToF32`, `CastToStr`, `CastF32ToStr`)
//! and string views/methods (`A4`: `StrCodepoints`, `StrSplit`, `StrLower`,
//! `StrUpper`, `StrTrim`), delegating directly to `zed-kernel`.

#![forbid(unsafe_code)]

use zed_kernel::{BuiltinAtoms, Prim, Value, eval_prim_cast, eval_prim_str_ext};
use zed_zir::PrimOp;

use crate::live_eval::types::LiveEvalError;

/// Evaluates `A1` cast and `A4` extended string primitives in M3, returning
/// `None` for unrelated primitives.
pub(crate) fn try_eval_cast_or_str_ext(
    op: PrimOp,
    args: &[Value],
    atoms: BuiltinAtoms,
    remaining_mem: usize,
) -> Option<Result<Value, LiveEvalError>> {
    if let Some(prim) = map_cast_prim(op) {
        return Some(eval_cast_m3(op, prim, args, atoms, remaining_mem));
    }
    let prim = map_str_ext_prim(op)?;
    Some(eval_str_ext_m3(op, prim, args, atoms, remaining_mem))
}

const fn map_cast_prim(op: PrimOp) -> Option<Prim> {
    match op {
        PrimOp::CastToInt => Some(Prim::CastToInt),
        PrimOp::CastToF64 => Some(Prim::CastToF64),
        PrimOp::CastToF32 => Some(Prim::CastToF32),
        PrimOp::CastFloatFormat => Some(Prim::CastFloatFormat),
        PrimOp::CastToStr => Some(Prim::CastToStr),
        PrimOp::CastF32ToStr => Some(Prim::CastF32ToStr),
        _ => None,
    }
}

const fn map_str_ext_prim(op: PrimOp) -> Option<Prim> {
    match op {
        PrimOp::StrCodepoints => Some(Prim::StrCodepoints),
        PrimOp::StrSplit => Some(Prim::StrSplit),
        PrimOp::StrJoin => Some(Prim::StrJoin),
        PrimOp::StrLower => Some(Prim::StrLower),
        PrimOp::StrUpper => Some(Prim::StrUpper),
        PrimOp::StrTrim => Some(Prim::StrTrim),
        PrimOp::StrNfc => Some(Prim::StrNfc),
        PrimOp::StrNfd => Some(Prim::StrNfd),
        PrimOp::StrNfkc => Some(Prim::StrNfkc),
        PrimOp::StrNfkd => Some(Prim::StrNfkd),
        _ => None,
    }
}

fn check_budget(needed: usize, remaining: usize) -> Result<(), LiveEvalError> {
    if needed > remaining {
        return Err(LiveEvalError::EvalLimitExceeded {
            reason: format!(
                "primitive allocation of {needed} bytes exceeds remaining memory limit {remaining}"
            ),
        });
    }
    Ok(())
}

fn estimate_cast_bytes(op: PrimOp, args: &[Value]) -> usize {
    match (op, args.first()) {
        (PrimOp::CastToInt, Some(Value::F64(f))) if f.get().is_finite() => {
            let exp_bits = (f.get().to_bits() >> 52) & 0x7FF;
            if exp_bits > 1023 {
                usize::try_from((exp_bits - 1023) / 8 + 16).unwrap_or(usize::MAX)
            } else {
                16
            }
        }
        (PrimOp::CastToStr | PrimOp::CastF32ToStr, Some(Value::Str(s))) => s.len(),
        (PrimOp::CastToStr | PrimOp::CastF32ToStr, Some(Value::Int(n))) => {
            usize::try_from(n.as_bigint().bits() / 3 + 16).unwrap_or(usize::MAX)
        }
        (PrimOp::CastToStr | PrimOp::CastF32ToStr, Some(_)) => 32,
        _ => 0,
    }
}

fn estimate_str_ext_bytes(op: PrimOp, args: &[Value]) -> usize {
    match (op, args) {
        (PrimOp::StrCodepoints, [Value::Str(s)]) => s.chars().count().saturating_mul(24),
        (PrimOp::StrSplit, [Value::Str(s), Value::Str(sep)]) => {
            if sep.is_empty() {
                s.chars().count().saturating_mul(32)
            } else {
                s.len().saturating_add(32)
            }
        }
        (PrimOp::StrJoin, [Value::Tuple(xs), Value::Str(sep)]) => {
            let elem_bytes: usize = xs
                .iter()
                .filter_map(|v| match v {
                    Value::Str(s) => Some(s.len()),
                    _ => None,
                })
                .fold(0usize, usize::saturating_add);
            let sep_bytes = xs.len().saturating_sub(1).saturating_mul(sep.len());
            elem_bytes.saturating_add(sep_bytes)
        }
        (
            PrimOp::StrLower
            | PrimOp::StrUpper
            | PrimOp::StrTrim
            | PrimOp::StrNfc
            | PrimOp::StrNfd
            | PrimOp::StrNfkc
            | PrimOp::StrNfkd,
            [Value::Str(s)],
        ) => s.len(),
        _ => 0,
    }
}

fn eval_cast_m3(
    op: PrimOp,
    prim: Prim,
    args: &[Value],
    atoms: BuiltinAtoms,
    remaining_mem: usize,
) -> Result<Value, LiveEvalError> {
    check_budget(estimate_cast_bytes(op, args), remaining_mem)?;
    eval_prim_cast(prim, args, atoms).map_err(|e| LiveEvalError::RuntimeError {
        reason: format!("kernel cast prim `{op:?}` failed: {e}"),
    })
}

fn eval_str_ext_m3(
    op: PrimOp,
    prim: Prim,
    args: &[Value],
    atoms: BuiltinAtoms,
    remaining_mem: usize,
) -> Result<Value, LiveEvalError> {
    check_budget(estimate_str_ext_bytes(op, args), remaining_mem)?;
    let out = eval_prim_str_ext(prim, args, atoms).map_err(|e| LiveEvalError::RuntimeError {
        reason: format!("kernel string ext prim `{op:?}` failed: {e}"),
    })?;
    if matches!(op, PrimOp::StrCodepoints | PrimOp::StrSplit)
        && let Value::Family(map) = &out
    {
        return Ok(Value::Tuple(map.values().cloned().collect()));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_num::{CanonF64, Int, Rat};

    fn mk_atoms() -> BuiltinAtoms {
        let mut interner = Interner::new();
        BuiltinAtoms::from_interner(&mut interner)
    }

    #[test]
    fn cast_m3_covers_all_ops_and_errors() {
        let atoms = mk_atoms();
        assert!(try_eval_cast_or_str_ext(PrimOp::Add, &[], atoms, 1024).is_none());

        let i7 = Value::Int(Int::from(7));
        let f_neg = Value::F64(CanonF64::new(-3.9));
        let f_big = Value::F64(CanonF64::new(1e30));
        let f_small = Value::F64(CanonF64::new(0.25));
        let f_nan = Value::F64(CanonF64::new(f64::NAN));
        let f32_01 = Value::F64(CanonF64::new(f64::from(0.1_f32)));
        let ev1 =
            |op, v: &Value, cap| try_eval_cast_or_str_ext(op, std::slice::from_ref(v), atoms, cap);

        assert_eq!(
            ev1(PrimOp::CastToInt, &f_neg, 1024),
            Some(Ok(Value::Int(Int::from(-3))))
        );
        assert!(matches!(
            ev1(PrimOp::CastToInt, &f_big, 1024),
            Some(Ok(Value::Int(_)))
        ));
        assert_eq!(
            ev1(PrimOp::CastToInt, &f_small, 1024),
            Some(Ok(Value::Int(Int::from(0))))
        );
        assert_eq!(
            ev1(PrimOp::CastToInt, &f_nan, 1024),
            Some(Ok(Value::atom(atoms.not_finite)))
        );
        assert_eq!(
            ev1(PrimOp::CastToF64, &i7, 1024),
            Some(Ok(Value::F64(CanonF64::new(7.0))))
        );
        assert_eq!(
            ev1(PrimOp::CastToF32, &Value::F64(CanonF64::new(0.1)), 1024),
            Some(Ok(f32_01.clone()))
        );
        assert_eq!(
            ev1(PrimOp::CastToStr, &i7, 1024),
            Some(Ok(Value::Str("7".to_owned())))
        );
        assert_eq!(
            ev1(PrimOp::CastToStr, &Value::Str("hi".to_owned()), 1024),
            Some(Ok(Value::Str("hi".to_owned())))
        );
        assert_eq!(
            ev1(PrimOp::CastF32ToStr, &f32_01, 1024),
            Some(Ok(Value::Str("0.1".to_owned())))
        );
        if let Ok(r) = Rat::new(Int::from(3), Int::from(2)) {
            assert_eq!(
                ev1(PrimOp::CastToStr, &Value::Rat(r), 1024),
                Some(Ok(Value::Str("3/2".to_owned())))
            );
        }
        assert!(matches!(
            ev1(PrimOp::CastToStr, &i7, 1),
            Some(Err(LiveEvalError::EvalLimitExceeded { .. }))
        ));
        assert!(matches!(
            ev1(PrimOp::CastToF64, &Value::Unit, 1024),
            Some(Err(LiveEvalError::RuntimeError { .. }))
        ));
    }

    #[test]
    fn str_ext_m3_covers_all_ops_budgets_and_errors() {
        let atoms = mk_atoms();
        let s = Value::Str("  Ab,Cd  ".to_owned());
        assert_eq!(
            try_eval_cast_or_str_ext(
                PrimOp::StrCodepoints,
                &[Value::Str("Aé".to_owned())],
                atoms,
                1024
            ),
            Some(Ok(Value::Tuple(vec![
                Value::Int(Int::from(65)),
                Value::Int(Int::from(0x00E9)),
            ])))
        );
        assert_eq!(
            try_eval_cast_or_str_ext(
                PrimOp::StrSplit,
                &[Value::Str("a,b".to_owned()), Value::Str(",".to_owned())],
                atoms,
                1024
            ),
            Some(Ok(Value::Tuple(vec![
                Value::Str("a".to_owned()),
                Value::Str("b".to_owned()),
            ])))
        );
        assert_eq!(
            try_eval_cast_or_str_ext(
                PrimOp::StrSplit,
                &[Value::Str("é!".to_owned()), Value::Str(String::new())],
                atoms,
                1024
            ),
            Some(Ok(Value::Tuple(vec![
                Value::Str("é".to_owned()),
                Value::Str("!".to_owned()),
            ])))
        );
        assert_eq!(
            try_eval_cast_or_str_ext(PrimOp::StrLower, std::slice::from_ref(&s), atoms, 1024),
            Some(Ok(Value::Str("  ab,cd  ".to_owned())))
        );
        assert_eq!(
            try_eval_cast_or_str_ext(PrimOp::StrUpper, std::slice::from_ref(&s), atoms, 1024),
            Some(Ok(Value::Str("  AB,CD  ".to_owned())))
        );
        assert_eq!(
            try_eval_cast_or_str_ext(PrimOp::StrTrim, std::slice::from_ref(&s), atoms, 1024),
            Some(Ok(Value::Str("Ab,Cd".to_owned())))
        );
        assert!(matches!(
            try_eval_cast_or_str_ext(PrimOp::StrCodepoints, std::slice::from_ref(&s), atoms, 1),
            Some(Err(LiveEvalError::EvalLimitExceeded { .. }))
        ));
        assert_eq!(
            try_eval_cast_or_str_ext(
                PrimOp::StrJoin,
                &[
                    Value::Tuple(vec![Value::Str("a".to_owned()), Value::Str("b".to_owned())]),
                    Value::Str("-".to_owned()),
                ],
                atoms,
                1024
            ),
            Some(Ok(Value::Str("a-b".to_owned())))
        );
        assert!(matches!(
            try_eval_cast_or_str_ext(
                PrimOp::StrJoin,
                &[
                    Value::Tuple(vec![
                        Value::Str("abcd".to_owned()),
                        Value::Str("efgh".to_owned())
                    ]),
                    Value::Str("-".to_owned()),
                ],
                atoms,
                2
            ),
            Some(Err(LiveEvalError::EvalLimitExceeded { .. }))
        ));
        assert!(matches!(
            try_eval_cast_or_str_ext(PrimOp::StrTrim, &[Value::Unit], atoms, 1024),
            Some(Err(LiveEvalError::RuntimeError { .. }))
        ));
    }
}
