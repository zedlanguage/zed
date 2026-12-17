//! Reference kernel evaluation for runtime `Utf8String` views (`::codepoints`)
//! and text methods (`.split`, `.lower`, `.upper`, `.trim`) (`R9-04c/A4`).

#![forbid(unsafe_code)]

use zed_num::Int;

use crate::coll_prims::{propagate_args, take_n};
use crate::error::{BuiltinAtoms, KernelError};
use crate::family::FamilyArena;
use crate::term::Prim;
use crate::unicode_norm::{NormForm, normalize_str};
use crate::value::Value;

/// Evaluates a standalone extended string primitive (`StrCodepoints`, `StrSplit`,
/// `StrLower`, `StrUpper`, `StrTrim`) over materialized [`Value`] arguments,
/// returning a materialized `Family` for array-valued results (`StrCodepoints`,
/// `StrSplit`) when invoked outside a lazy `EvalSession`.
pub fn eval_prim_str_ext(
    prim: Prim,
    args: &[Value],
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let mut fams = FamilyArena::new();
    let out = eval_str_ext_prim(&mut fams, prim, args.to_vec(), atoms)?;
    if let Value::Lazy(fid) = out
        && let Some(root) = fams.pvec_root(fid)
    {
        let items = fams.pvecs.to_vec(root);
        let fam = items
            .into_iter()
            .enumerate()
            .map(|(idx, v)| (Value::Int(Int::from(idx as i64)), v))
            .collect();
        return Ok(Value::Family(fam));
    }
    Ok(out)
}

pub(crate) fn eval_str_ext_prim(
    families: &mut FamilyArena,
    prim: Prim,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    match prim {
        Prim::StrCodepoints => eval_str_codepoints(families, args),
        Prim::StrSplit => eval_str_split(families, args, atoms),
        Prim::StrJoin => eval_str_join(families, args, atoms),
        Prim::StrLower => eval_str_unary_map(args, Prim::StrLower, str::to_lowercase),
        Prim::StrUpper => eval_str_unary_map(args, Prim::StrUpper, str::to_uppercase),
        Prim::StrTrim => eval_str_unary_map(args, Prim::StrTrim, |s| s.trim().to_owned()),
        Prim::StrNfc => eval_str_unary_map(args, Prim::StrNfc, |s| {
            normalize_str(s, NormForm::Nfc).into_owned()
        }),
        Prim::StrNfd => eval_str_unary_map(args, Prim::StrNfd, |s| {
            normalize_str(s, NormForm::Nfd).into_owned()
        }),
        Prim::StrNfkc => eval_str_unary_map(args, Prim::StrNfkc, |s| {
            normalize_str(s, NormForm::Nfkc).into_owned()
        }),
        Prim::StrNfkd => eval_str_unary_map(args, Prim::StrNfkd, |s| {
            normalize_str(s, NormForm::Nfkd).into_owned()
        }),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn eval_str_codepoints(families: &mut FamilyArena, args: Vec<Value>) -> Result<Value, KernelError> {
    let prim = Prim::StrCodepoints;
    let [s_val] = take_n::<1>(args, prim)?;
    if s_val.is_atom() {
        return Ok(s_val);
    }
    let Value::Str(ref s) = s_val else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let elems: Vec<Value> = s
        .chars()
        .map(|ch| Value::Int(Int::from(i64::from(ch as u32))))
        .collect();
    let root = families.pvecs.build_from_vec(elems);
    Ok(Value::Lazy(families.alloc_pvec(root)))
}

fn eval_str_split(
    families: &mut FamilyArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::StrSplit;
    let [s_val, sep_val] = take_n::<2>(args, prim)?;
    if s_val.is_atom() || sep_val.is_atom() {
        return propagate_args(
            prim,
            &[
                (&s_val, matches!(s_val, Value::Str(_))),
                (&sep_val, matches!(sep_val, Value::Str(_))),
            ],
            atoms,
        );
    }
    let (Value::Str(s), Value::Str(sep)) = (&s_val, &sep_val) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let elems: Vec<Value> = if sep.is_empty() {
        s.chars().map(|ch| Value::Str(ch.to_string())).collect()
    } else {
        s.split(sep.as_str())
            .map(|seg| Value::Str(seg.to_owned()))
            .collect()
    };
    let root = families.pvecs.build_from_vec(elems);
    Ok(Value::Lazy(families.alloc_pvec(root)))
}

fn eval_str_join(
    families: &FamilyArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::StrJoin;
    let [arr_val, sep_val] = take_n::<2>(args, prim)?;
    let is_arr = matches!(arr_val, Value::Tuple(_))
        || matches!(arr_val, Value::Lazy(fid) if families.pvec_root(fid).is_some());
    if arr_val.is_atom() || sep_val.is_atom() {
        return propagate_args(
            prim,
            &[
                (&arr_val, is_arr),
                (&sep_val, matches!(sep_val, Value::Str(_))),
            ],
            atoms,
        );
    }
    let Value::Str(ref sep) = sep_val else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let owned_items: Vec<Value>;
    let items: &[Value] = match &arr_val {
        Value::Tuple(xs) => xs.as_slice(),
        Value::Lazy(fid) => {
            let root = families
                .pvec_root(*fid)
                .ok_or(KernelError::TypeMismatch { prim })?;
            owned_items = families.pvecs.to_vec(root);
            &owned_items
        }
        _ => return Err(KernelError::TypeMismatch { prim }),
    };
    if items.is_empty() {
        return Ok(Value::Str(String::new()));
    }
    let mut total: usize = 0;
    for (idx, item) in items.iter().enumerate() {
        let Value::Str(s) = item else {
            return Err(KernelError::TypeMismatch { prim });
        };
        total = total.saturating_add(s.len());
        if idx + 1 < items.len() {
            total = total.saturating_add(sep.len());
        }
    }
    let mut out = String::with_capacity(total);
    for (idx, item) in items.iter().enumerate() {
        if let Value::Str(s) = item {
            out.push_str(s);
        }
        if idx + 1 < items.len() {
            out.push_str(sep);
        }
    }
    Ok(Value::Str(out))
}

fn eval_str_unary_map(
    args: Vec<Value>,
    prim: Prim,
    f: fn(&str) -> String,
) -> Result<Value, KernelError> {
    let [s_val] = take_n::<1>(args, prim)?;
    if s_val.is_atom() {
        return Ok(s_val);
    }
    let Value::Str(ref s) = s_val else {
        return Err(KernelError::TypeMismatch { prim });
    };
    Ok(Value::Str(f(s)))
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use zed_intern::Interner;

    fn fam_of(items: Vec<Value>) -> Value {
        let mut m = BTreeMap::new();
        for (i, v) in items.into_iter().enumerate() {
            m.insert(Value::Int(Int::from(i as i64)), v);
        }
        Value::Family(m)
    }

    #[test]
    fn kernel_str_ext_prims_cover_views_methods_unicode_atoms_and_errors() {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let err_a = Value::atom(atoms.div_by_zero);
        let s = Value::Str("aé🚀".to_owned());

        assert_eq!(
            eval_prim_str_ext(Prim::StrCodepoints, std::slice::from_ref(&s), atoms),
            Ok(fam_of(vec![
                Value::Int(Int::from('a' as i64)),
                Value::Int(Int::from('é' as i64)),
                Value::Int(Int::from('🚀' as i64)),
            ]))
        );
        assert_eq!(
            eval_prim_str_ext(
                Prim::StrSplit,
                &[Value::Str("a,,b".to_owned()), Value::Str(",".to_owned())],
                atoms
            ),
            Ok(fam_of(vec![
                Value::Str("a".to_owned()),
                Value::Str(String::new()),
                Value::Str("b".to_owned()),
            ]))
        );
        assert_eq!(
            eval_prim_str_ext(
                Prim::StrSplit,
                &[s.clone(), Value::Str(String::new())],
                atoms
            ),
            Ok(fam_of(vec![
                Value::Str("a".to_owned()),
                Value::Str("é".to_owned()),
                Value::Str("🚀".to_owned()),
            ]))
        );
        assert_eq!(
            eval_prim_str_ext(Prim::StrLower, &[Value::Str("HeLLo Ä".to_owned())], atoms),
            Ok(Value::Str("hello ä".to_owned()))
        );
        assert_eq!(
            eval_prim_str_ext(Prim::StrUpper, &[Value::Str("HeLLo ß".to_owned())], atoms),
            Ok(Value::Str("HELLO SS".to_owned()))
        );
        assert_eq!(
            eval_prim_str_ext(
                Prim::StrTrim,
                &[Value::Str("\u{00A0} hi \n\t".to_owned())],
                atoms
            ),
            Ok(Value::Str("hi".to_owned()))
        );
        let src = Value::Str("cafe\u{0301} \u{FB01}le \u{D55C}".to_owned());
        assert_eq!(
            eval_prim_str_ext(Prim::StrNfc, std::slice::from_ref(&src), atoms),
            Ok(Value::Str("caf\u{00E9} \u{FB01}le \u{D55C}".to_owned()))
        );
        assert_eq!(
            eval_prim_str_ext(Prim::StrNfd, std::slice::from_ref(&src), atoms),
            Ok(Value::Str(
                "cafe\u{0301} \u{FB01}le \u{1112}\u{1161}\u{11AB}".to_owned()
            ))
        );
        assert_eq!(
            eval_prim_str_ext(Prim::StrNfkc, std::slice::from_ref(&src), atoms),
            Ok(Value::Str("caf\u{00E9} file \u{D55C}".to_owned()))
        );
        assert_eq!(
            eval_prim_str_ext(Prim::StrNfkd, std::slice::from_ref(&src), atoms),
            Ok(Value::Str(
                "cafe\u{0301} file \u{1112}\u{1161}\u{11AB}".to_owned()
            ))
        );

        assert_eq!(
            eval_prim_str_ext(Prim::StrSplit, &[s.clone(), err_a.clone()], atoms),
            Ok(err_a.clone())
        );
        assert_eq!(
            eval_prim_str_ext(Prim::StrSplit, &[err_a.clone(), s.clone()], atoms),
            Ok(err_a.clone())
        );
        for prim in [
            Prim::StrCodepoints,
            Prim::StrLower,
            Prim::StrUpper,
            Prim::StrTrim,
            Prim::StrNfc,
            Prim::StrNfd,
            Prim::StrNfkc,
            Prim::StrNfkd,
        ] {
            assert_eq!(
                eval_prim_str_ext(prim, std::slice::from_ref(&err_a), atoms),
                Ok(err_a.clone())
            );
            assert!(eval_prim_str_ext(prim, &[], atoms).is_err());
            assert!(eval_prim_str_ext(prim, &[Value::Bool(true)], atoms).is_err());
        }
        assert!(eval_prim_str_ext(Prim::StrSplit, &[s], atoms).is_err());
        assert!(eval_prim_str_ext(Prim::StrSplit, &[Value::Unit, Value::Unit], atoms).is_err());
        let arr_empty = Value::Tuple(vec![]);
        let arr_ab = Value::Tuple(vec![
            Value::Str("a".to_owned()),
            Value::Str("é🚀".to_owned()),
        ]);
        let arr_bad = Value::Tuple(vec![Value::Str("a".to_owned()), Value::Bool(true)]);
        let sep_c = Value::Str(",".to_owned());
        assert_eq!(
            eval_prim_str_ext(Prim::StrJoin, &[arr_empty, sep_c.clone()], atoms),
            Ok(Value::Str(String::new()))
        );
        assert_eq!(
            eval_prim_str_ext(Prim::StrJoin, &[arr_ab.clone(), sep_c.clone()], atoms),
            Ok(Value::Str("a,é🚀".to_owned()))
        );
        assert_eq!(
            eval_prim_str_ext(Prim::StrJoin, &[arr_ab.clone(), err_a.clone()], atoms),
            Ok(err_a.clone())
        );
        assert_eq!(
            eval_prim_str_ext(Prim::StrJoin, &[err_a.clone(), sep_c.clone()], atoms),
            Ok(err_a.clone())
        );
        assert!(eval_prim_str_ext(Prim::StrJoin, &[arr_bad, sep_c.clone()], atoms).is_err());
        assert!(eval_prim_str_ext(Prim::StrJoin, &[arr_ab, Value::Unit], atoms).is_err());
        assert!(eval_prim_str_ext(Prim::StrJoin, &[Value::Unit, sep_c], atoms).is_err());
        assert!(eval_prim_str_ext(Prim::StrJoin, &[], atoms).is_err());
        let mut fams = FamilyArena::new();
        let pvec_root = fams
            .pvecs
            .build_from_vec(vec![Value::Str("x".to_owned()), Value::Str("y".to_owned())]);
        let lazy_arr = Value::Lazy(fams.alloc_pvec(pvec_root));
        assert_eq!(
            eval_str_ext_prim(
                &mut fams,
                Prim::StrJoin,
                vec![lazy_arr, Value::Str("-".to_owned())],
                atoms
            ),
            Ok(Value::Str("x-y".to_owned()))
        );
        assert!(eval_prim_str_ext(Prim::Add, &[], atoms).is_err());
    }
}
