//! Compile-time partial-evaluation folding for numeric/string casts (`A1`) and
//! extended string methods (`A4`) over [`ConstVal`] (`R9-04c`).

#![forbid(unsafe_code)]

use zed_kernel::unicode_norm::{NormForm, normalize_str};
use zed_num::{
    CanonF32, CanonF64, f64_to_int_trunc, format_f32_canonical, format_f64_canonical,
    int_to_f32_round, int_to_f64_round, parse_f64_str, parse_int_str, rat_to_f32_round,
    rat_to_f64_round, rat_to_int_trunc, round_f64_by_format_tag, round_int_by_format_tag,
    round_rat_by_format_tag,
};
use zed_zir::{ConstVal, PrimOp};

use crate::mix::eval_kernel::{KernelPrimOutcome, finish_const_outcome};

/// Returns `true` when `op` is a pure, non-trapping cast or extended string
/// primitive eligible for constant-body folding.
#[must_use]
pub(crate) const fn is_pure_non_trapping_cast_or_str_op(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::CastToF64
            | PrimOp::CastToF32
            | PrimOp::CastFloatFormat
            | PrimOp::CastToStr
            | PrimOp::CastF32ToStr
            | PrimOp::StrCodepoints
            | PrimOp::StrSplit
            | PrimOp::StrJoin
            | PrimOp::StrLower
            | PrimOp::StrUpper
            | PrimOp::StrTrim
            | PrimOp::StrNfc
            | PrimOp::StrNfd
            | PrimOp::StrNfkc
            | PrimOp::StrNfkd
    )
}

fn fold_cast_to_str(arg: &ConstVal, is_f32: bool) -> Option<ConstVal> {
    match arg {
        ConstVal::Str(s) => Some(ConstVal::Str(s.clone())),
        ConstVal::Int(n) => Some(ConstVal::Str(n.to_string())),
        ConstVal::Bool(b) => Some(ConstVal::Str(if *b { "true" } else { "false" }.to_owned())),
        ConstVal::F32(f) => Some(ConstVal::Str(format_f32_canonical(f.get()))),
        ConstVal::F64(f) => Some(ConstVal::Str(if is_f32 {
            format_f32_canonical(f.get() as f32)
        } else {
            format_f64_canonical(f.get())
        })),
        ConstVal::Rat(r) => Some(ConstVal::Str(format!("{}/{}", r.num(), r.den()))),
        _ => None,
    }
}

/// Attempts compile-time folding of cast (`CastTo*`) and unary string
/// transformation (`StrLower`, `StrUpper`, `StrTrim`) primitives over constants.
///
/// Non-finite `CastToInt` returns `KernelPrimOutcome::Residualize` so runtime
/// `#notFinite` semantics match all four differential tiers identically.
pub(crate) fn try_eval_cast_or_str_ext(
    op: PrimOp,
    args: &[ConstVal],
    remaining_mem: usize,
) -> Option<KernelPrimOutcome> {
    if op == PrimOp::CastFloatFormat {
        return eval_cast_float_format_const(args, remaining_mem);
    }
    let [arg] = args else {
        return None;
    };
    if matches!(arg, ConstVal::Atom(_)) {
        return (matches!(op, PrimOp::CastToInt) || is_pure_non_trapping_cast_or_str_op(op))
            .then_some(KernelPrimOutcome::Residualize);
    }
    let folded = match op {
        PrimOp::CastToInt => match arg {
            ConstVal::Int(n) => Some(ConstVal::Int(n.clone())),
            ConstVal::F64(f) => f64_to_int_trunc(f.get()).map(ConstVal::Int),
            ConstVal::F32(f) => f64_to_int_trunc(f64::from(f.get())).map(ConstVal::Int),
            ConstVal::Rat(r) => Some(ConstVal::Int(rat_to_int_trunc(r))),
            ConstVal::Str(s) => parse_int_str(s).map(ConstVal::Int),
            _ => None,
        },
        PrimOp::CastToF64 => match arg {
            ConstVal::F64(f) => Some(ConstVal::F64(CanonF64::new(f.get()))),
            ConstVal::F32(f) => Some(ConstVal::F64(CanonF64::new(f64::from(f.get())))),
            ConstVal::Int(n) => Some(ConstVal::F64(CanonF64::new(int_to_f64_round(n)))),
            ConstVal::Rat(r) => Some(ConstVal::F64(CanonF64::new(rat_to_f64_round(r)))),
            ConstVal::Str(s) => parse_f64_str(s).map(|v| ConstVal::F64(CanonF64::new(v))),
            _ => None,
        },
        PrimOp::CastToF32 => match arg {
            ConstVal::F32(f) => Some(ConstVal::F32(CanonF32::new(f.get()))),
            ConstVal::F64(f) => Some(ConstVal::F32(CanonF32::new(f.get() as f32))),
            ConstVal::Int(n) => Some(ConstVal::F32(CanonF32::new(int_to_f32_round(n)))),
            ConstVal::Rat(r) => Some(ConstVal::F32(CanonF32::new(rat_to_f32_round(r)))),
            _ => None,
        },
        PrimOp::CastToStr | PrimOp::CastF32ToStr => {
            fold_cast_to_str(arg, matches!(op, PrimOp::CastF32ToStr))
        }
        PrimOp::StrLower => match arg {
            ConstVal::Str(s) => Some(ConstVal::Str(s.to_lowercase())),
            _ => None,
        },
        PrimOp::StrUpper => match arg {
            ConstVal::Str(s) => Some(ConstVal::Str(s.to_uppercase())),
            _ => None,
        },
        PrimOp::StrTrim => match arg {
            ConstVal::Str(s) => Some(ConstVal::Str(s.trim().to_owned())),
            _ => None,
        },
        PrimOp::StrNfc => match arg {
            ConstVal::Str(s) => Some(ConstVal::Str(normalize_str(s, NormForm::Nfc).into_owned())),
            _ => None,
        },
        PrimOp::StrNfd => match arg {
            ConstVal::Str(s) => Some(ConstVal::Str(normalize_str(s, NormForm::Nfd).into_owned())),
            _ => None,
        },
        PrimOp::StrNfkc => match arg {
            ConstVal::Str(s) => Some(ConstVal::Str(normalize_str(s, NormForm::Nfkc).into_owned())),
            _ => None,
        },
        PrimOp::StrNfkd => match arg {
            ConstVal::Str(s) => Some(ConstVal::Str(normalize_str(s, NormForm::Nfkd).into_owned())),
            _ => None,
        },
        _ => return None,
    };
    Some(match folded {
        Some(c) => finish_const_outcome(c, remaining_mem),
        None => KernelPrimOutcome::Residualize,
    })
}

fn eval_cast_float_format_const(
    args: &[ConstVal],
    remaining_mem: usize,
) -> Option<KernelPrimOutcome> {
    let [arg, fmt_arg] = args else {
        return None;
    };
    if matches!(arg, ConstVal::Atom(_)) || matches!(fmt_arg, ConstVal::Atom(_)) {
        return Some(KernelPrimOutcome::Residualize);
    }
    let ConstVal::Int(tag_int) = fmt_arg else {
        return Some(KernelPrimOutcome::Residualize);
    };
    let Some(tag) = tag_int.to_i64().and_then(|v| u8::try_from(v).ok()) else {
        return Some(KernelPrimOutcome::Residualize);
    };
    let rounded = match arg {
        ConstVal::F64(f) => round_f64_by_format_tag(f.get(), tag),
        ConstVal::F32(f) => round_f64_by_format_tag(f64::from(f.get()), tag),
        ConstVal::Int(n) => round_int_by_format_tag(n, tag),
        ConstVal::Rat(r) => round_rat_by_format_tag(r, tag),
        _ => None,
    };
    Some(match rounded {
        Some(v) => finish_const_outcome(ConstVal::F64(CanonF64::new(v)), remaining_mem),
        None => KernelPrimOutcome::Residualize,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::SymId;
    use zed_num::{Int, Rat};

    #[test]
    fn fold_numeric_casts_cover_carriers_and_residualize_non_finite() {
        let ev = |op, c| try_eval_cast_or_str_ext(op, &[c], 1024);
        assert!(matches!(
            ev(PrimOp::CastToInt, ConstVal::F64(CanonF64::new(-4.9))),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Int(n), .. }) if n == Int::from(-4)
        ));
        assert!(matches!(
            ev(PrimOp::CastToInt, ConstVal::F32(CanonF32::new(3.7))),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Int(n), .. }) if n == Int::from(3)
        ));
        assert!(matches!(
            ev(PrimOp::CastToInt, ConstVal::Int(Int::from(9))),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Int(n), .. }) if n == Int::from(9)
        ));
        assert_eq!(
            ev(PrimOp::CastToInt, ConstVal::F64(CanonF64::new(f64::NAN))),
            Some(KernelPrimOutcome::Residualize)
        );
        assert_eq!(
            ev(PrimOp::CastToInt, ConstVal::Atom(SymId(1))),
            Some(KernelPrimOutcome::Residualize)
        );
        assert!(matches!(
            ev(PrimOp::CastToF64, ConstVal::Int(Int::from(7))),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::F64(f), .. }) if f == CanonF64::new(7.0)
        ));
        assert!(matches!(
            ev(PrimOp::CastToF64, ConstVal::F32(CanonF32::new(1.5))),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::F64(f), .. }) if f == CanonF64::new(1.5)
        ));
        assert!(matches!(
            ev(PrimOp::CastToF64, ConstVal::F64(CanonF64::new(2.5))),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::F64(f), .. }) if f == CanonF64::new(2.5)
        ));
        assert!(matches!(
            ev(PrimOp::CastToF32, ConstVal::Int(Int::from(7))),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::F32(f), .. }) if f == CanonF32::new(7.0)
        ));
        assert!(matches!(
            ev(PrimOp::CastToF32, ConstVal::F64(CanonF64::new(0.1))),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::F32(f), .. }) if f == CanonF32::new(0.1_f32)
        ));
        assert!(matches!(
            ev(PrimOp::CastToF32, ConstVal::F32(CanonF32::new(0.5))),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::F32(f), .. }) if f == CanonF32::new(0.5)
        ));
        if let Ok(r) = Rat::new(Int::from(5), Int::from(2)) {
            assert!(matches!(
                ev(PrimOp::CastToInt, ConstVal::Rat(r.clone())),
                Some(KernelPrimOutcome::Evaluated { value: ConstVal::Int(n), .. }) if n == Int::from(2)
            ));
            assert!(matches!(
                ev(PrimOp::CastToF64, ConstVal::Rat(r.clone())),
                Some(KernelPrimOutcome::Evaluated { value: ConstVal::F64(f), .. }) if f == CanonF64::new(2.5)
            ));
            assert!(matches!(
                ev(PrimOp::CastToF32, ConstVal::Rat(r)),
                Some(KernelPrimOutcome::Evaluated { value: ConstVal::F32(f), .. }) if f == CanonF32::new(2.5)
            ));
        }
    }

    #[test]
    fn fold_str_casts_and_methods_cover_carriers_and_residualize_bad_args() {
        let ev = |op, c| try_eval_cast_or_str_ext(op, &[c], 1024);
        if let Ok(r) = Rat::new(Int::from(5), Int::from(2)) {
            assert!(matches!(
                ev(PrimOp::CastToStr, ConstVal::Rat(r)),
                Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "5/2"
            ));
        }
        assert!(matches!(
            ev(PrimOp::CastToStr, ConstVal::Bool(true)),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "true"
        ));
        assert!(matches!(
            ev(PrimOp::CastToStr, ConstVal::Bool(false)),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "false"
        ));
        assert!(matches!(
            ev(PrimOp::CastToStr, ConstVal::Int(Int::from(-9))),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "-9"
        ));
        assert!(matches!(
            ev(PrimOp::CastToStr, ConstVal::Str("ok".to_owned())),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "ok"
        ));
        assert!(matches!(
            ev(PrimOp::CastToStr, ConstVal::F64(CanonF64::new(1.5))),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "1.5"
        ));
        assert!(matches!(
            ev(PrimOp::CastF32ToStr, ConstVal::F32(CanonF32::new(0.1))),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "0.1"
        ));
        assert!(matches!(
            ev(PrimOp::CastF32ToStr, ConstVal::F64(CanonF64::new(f64::from(0.1_f32)))),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "0.1"
        ));
        assert!(matches!(
            ev(PrimOp::StrLower, ConstVal::Str("AbC".to_owned())),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "abc"
        ));
        assert!(matches!(
            ev(PrimOp::StrUpper, ConstVal::Str("AbC".to_owned())),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "ABC"
        ));
        assert!(matches!(
            ev(PrimOp::StrTrim, ConstVal::Str(" hi ".to_owned())),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "hi"
        ));
        for bad_op in [
            PrimOp::CastToInt,
            PrimOp::CastToF64,
            PrimOp::CastToF32,
            PrimOp::CastToStr,
            PrimOp::StrLower,
            PrimOp::StrUpper,
            PrimOp::StrTrim,
            PrimOp::StrNfc,
            PrimOp::StrNfd,
            PrimOp::StrNfkc,
            PrimOp::StrNfkd,
        ] {
            assert_eq!(
                ev(bad_op, ConstVal::Unit),
                Some(KernelPrimOutcome::Residualize)
            );
        }
        assert!(matches!(
            ev(PrimOp::CastToInt, ConstVal::Str("-42".to_owned())),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Int(n), .. }) if n == Int::from(-42)
        ));
        assert_eq!(
            ev(PrimOp::CastToInt, ConstVal::Str("bad".to_owned())),
            Some(KernelPrimOutcome::Residualize)
        );
        assert!(matches!(
            ev(PrimOp::CastToF64, ConstVal::Str("2.5".to_owned())),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::F64(f), .. }) if f == CanonF64::new(2.5)
        ));
        assert_eq!(
            ev(PrimOp::CastToF64, ConstVal::Str("bad".to_owned())),
            Some(KernelPrimOutcome::Residualize)
        );
        assert_eq!(ev(PrimOp::Add, ConstVal::Unit), None);
        assert_eq!(try_eval_cast_or_str_ext(PrimOp::CastToInt, &[], 1024), None);
        assert!(is_pure_non_trapping_cast_or_str_op(PrimOp::CastToF64));
        assert!(is_pure_non_trapping_cast_or_str_op(PrimOp::StrTrim));
        assert!(is_pure_non_trapping_cast_or_str_op(PrimOp::StrNfc));
        assert!(is_pure_non_trapping_cast_or_str_op(PrimOp::StrNfkd));
        assert!(matches!(
            ev(PrimOp::StrNfc, ConstVal::Str("cafe\u{0301}".to_owned())),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "caf\u{00E9}"
        ));
        assert!(matches!(
            ev(PrimOp::StrNfd, ConstVal::Str("caf\u{00E9}".to_owned())),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "cafe\u{0301}"
        ));
        assert!(matches!(
            ev(PrimOp::StrNfkc, ConstVal::Str("\u{FB01}le".to_owned())),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "file"
        ));
        assert!(matches!(
            ev(PrimOp::StrNfkd, ConstVal::Str("\u{FB01}\u{00E9}".to_owned())),
            Some(KernelPrimOutcome::Evaluated { value: ConstVal::Str(s), .. }) if s == "fie\u{0301}"
        ));
        assert!(!is_pure_non_trapping_cast_or_str_op(PrimOp::CastToInt));
    }

    #[test]
    fn fold_cast_float_format_covers_carriers_and_edge_cases() {
        let ev2 = |a, b| try_eval_cast_or_str_ext(PrimOp::CastFloatFormat, &[a, b], 1024);
        assert!(
            try_eval_cast_or_str_ext(
                PrimOp::CastFloatFormat,
                &[ConstVal::Int(Int::from(1))],
                1024
            )
            .is_none()
        );
        let tag_f16 = ConstVal::Int(Int::from(0));
        assert!(matches!(
            ev2(ConstVal::F64(CanonF64::new(1.5)), tag_f16.clone()),
            Some(KernelPrimOutcome::Evaluated {
                value: ConstVal::F64(_),
                ..
            })
        ));
        assert!(matches!(
            ev2(ConstVal::F32(CanonF32::new(2.5)), tag_f16.clone()),
            Some(KernelPrimOutcome::Evaluated {
                value: ConstVal::F64(_),
                ..
            })
        ));
        assert!(matches!(
            ev2(ConstVal::Int(Int::from(3)), tag_f16.clone()),
            Some(KernelPrimOutcome::Evaluated {
                value: ConstVal::F64(_),
                ..
            })
        ));
        assert!(matches!(
            ev2(
                ConstVal::Rat(Rat::new(Int::from(1), Int::from(2)).unwrap()),
                tag_f16.clone()
            ),
            Some(KernelPrimOutcome::Evaluated {
                value: ConstVal::F64(_),
                ..
            })
        ));
        assert!(matches!(
            ev2(ConstVal::Bool(true), tag_f16.clone()),
            Some(KernelPrimOutcome::Residualize)
        ));
        assert!(matches!(
            ev2(ConstVal::Atom(SymId(1)), tag_f16.clone()),
            Some(KernelPrimOutcome::Residualize)
        ));
        assert!(matches!(
            ev2(ConstVal::F64(CanonF64::new(1.0)), ConstVal::Atom(SymId(1))),
            Some(KernelPrimOutcome::Residualize)
        ));
        assert!(matches!(
            ev2(ConstVal::F64(CanonF64::new(1.0)), ConstVal::Bool(false)),
            Some(KernelPrimOutcome::Residualize)
        ));
        assert!(matches!(
            ev2(
                ConstVal::F64(CanonF64::new(1.0)),
                ConstVal::Int(Int::from(-1))
            ),
            Some(KernelPrimOutcome::Residualize)
        ));
        assert!(matches!(
            ev2(
                ConstVal::F64(CanonF64::new(1.0)),
                ConstVal::Int(Int::from(255))
            ),
            Some(KernelPrimOutcome::Residualize)
        ));
    }
}
