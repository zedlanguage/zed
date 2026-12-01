//! Exhaustive unit tests covering `analysis`, `value`, `prim`, `reduce`,
//! `eval`, `eval_frames`, `eval_gen`, `port`, and `term` paths and error cases.

use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};

use zed_kernel::{
    BuiltinAtoms, CanonicalTreeFold, FoldPolicy, KernelError, Prim, Value, eval_prim_scalar,
    fold_values_prim,
};

#[test]
fn scalar_primitives_and_reduce_exhaustive_branches() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let err = Value::atom(atoms.div_by_zero);
    let i1 = Value::Int(Int::from(3));
    let i2 = Value::Int(Int::from(2));
    let r1 = Value::Rat(Rat::from_int(Int::from(3)));
    let r2 = Value::Rat(Rat::from_int(Int::from(2)));
    let r0 = Value::Rat(Rat::zero());
    let f1 = Value::F64(CanonF64::new(3.0));
    let f2 = Value::F64(CanonF64::new(2.0));
    let fnan = Value::F64(CanonF64::new(f64::NAN));
    let bt = Value::Bool(true);
    let bf = Value::Bool(false);
    let sa = Value::Str("a".to_owned());

    // Unary & comparison & bitwise & arithmetic across Int/Rat/F64/Bool/Str/Tuple/KeyPath.
    assert_eq!(
        eval_prim_scalar(Prim::Ne, &[i1.clone(), i2.clone()], atoms),
        Ok(bt.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::IsAtom, &[err.clone(), err.clone()], atoms),
        Ok(bt.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::IsAtom, &[i1.clone(), err.clone()], atoms),
        Ok(bf.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::Neg, std::slice::from_ref(&i1), atoms),
        Ok(Value::Int(Int::from(-3)))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Neg, std::slice::from_ref(&r1), atoms),
        Ok(Value::Rat(Rat::from_int(Int::from(-3))))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Neg, std::slice::from_ref(&f1), atoms),
        Ok(Value::F64(CanonF64::new(-3.0)))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Abs, &[Value::Int(Int::from(-3))], atoms),
        Ok(i1.clone())
    );
    assert_eq!(
        eval_prim_scalar(
            Prim::Abs,
            &[Value::Rat(Rat::from_int(Int::from(-3)))],
            atoms
        ),
        Ok(r1.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::Abs, &[Value::F64(CanonF64::new(-3.0))], atoms),
        Ok(f1.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::Not, std::slice::from_ref(&bt), atoms),
        Ok(bf.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::Neg, std::slice::from_ref(&err), atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::PathLen, &[Value::KeyPath(vec![i1.clone()])], atoms),
        Ok(Value::Int(Int::one()))
    );
    assert_eq!(
        eval_prim_scalar(Prim::PathLen, std::slice::from_ref(&i1), atoms),
        Ok(Value::Int(Int::one()))
    );

    assert_eq!(
        eval_prim_scalar(Prim::Add, &[r1.clone(), r2.clone()], atoms),
        Ok(Value::Rat(Rat::from_int(Int::from(5))))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Sub, &[r1.clone(), r2.clone()], atoms),
        Ok(Value::Rat(Rat::one()))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Mul, &[r1.clone(), r2.clone()], atoms),
        Ok(Value::Rat(Rat::from_int(Int::from(6))))
    );
    assert_eq!(
        eval_prim_scalar(Prim::FDiv, &[r1.clone(), r0], atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Sub, &[f1.clone(), f2.clone()], atoms),
        Ok(Value::F64(CanonF64::new(1.0)))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Mul, &[f1.clone(), f2.clone()], atoms),
        Ok(Value::F64(CanonF64::new(6.0)))
    );
    assert_eq!(
        eval_prim_scalar(Prim::FDiv, &[f1.clone(), f2.clone()], atoms),
        Ok(Value::F64(CanonF64::new(1.5)))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Pow, &[i2.clone(), i1.clone()], atoms),
        Ok(Value::Int(Int::from(8)))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Pow, &[i2.clone(), Value::Int(Int::from(-1))], atoms),
        Ok(Value::atom(atoms.invalid))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Pow, &[f2.clone(), i1.clone()], atoms),
        Ok(Value::F64(CanonF64::new(8.0)))
    );
    assert_eq!(
        eval_prim_scalar(Prim::And, &[bt.clone(), bf.clone()], atoms),
        Ok(bf.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::Or, &[bt.clone(), bf.clone()], atoms),
        Ok(bt.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::BitAnd, &[i1.clone(), i2.clone()], atoms),
        Ok(i2.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::BitOr, &[i1.clone(), i2.clone()], atoms),
        Ok(i1.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::BitXor, &[i1.clone(), i2.clone()], atoms),
        Ok(Value::Int(Int::one()))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Lt, &[f2.clone(), f1.clone()], atoms),
        Ok(bt.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::Le, &[f1.clone(), f1.clone()], atoms),
        Ok(bt.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::Gt, &[f1.clone(), f2.clone()], atoms),
        Ok(bt.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::Ge, &[f1.clone(), f2.clone()], atoms),
        Ok(bt.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::Le, &[i1.clone(), i1.clone()], atoms),
        Ok(bt.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::Gt, &[i2.clone(), i1.clone()], atoms),
        Ok(bf.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::Ge, &[i2.clone(), i1.clone()], atoms),
        Ok(bf.clone())
    );
    assert_eq!(
        eval_prim_scalar(
            Prim::Lt,
            &[Value::Tuple(vec![fnan]), Value::Tuple(vec![f1.clone()])],
            atoms
        ),
        Ok(bf.clone())
    );
    assert_eq!(
        eval_prim_scalar(
            Prim::TupleGet,
            &[Value::Tuple(vec![i1.clone()]), Value::Int(Int::from(5))],
            atoms
        ),
        Ok(Value::atom(atoms.out_of_bounds))
    );
    assert_eq!(
        eval_prim_scalar(
            Prim::TupleGet,
            &[Value::Tuple(vec![i1.clone()]), Value::Int(Int::from(-1))],
            atoms
        ),
        Ok(Value::atom(atoms.out_of_bounds))
    );
    assert_eq!(
        eval_prim_scalar(
            Prim::PathGet,
            &[Value::KeyPath(vec![i1.clone()]), Value::Int(Int::from(-1))],
            atoms
        ),
        Ok(Value::UnboundKey)
    );
    assert_eq!(
        eval_prim_scalar(
            Prim::PathGet,
            &[i1.clone(), Value::Int(Int::from(1))],
            atoms
        ),
        Ok(Value::UnboundKey)
    );

    // Atom propagation across valid sibling args vs TypeMismatch on invalid sibling args.
    for (p, valid_sib, bad_sib) in [
        (Prim::Add, r1.clone(), bt.clone()),
        (Prim::FDiv, f1.clone(), i1.clone()),
        (Prim::Min, Value::Tuple(vec![i1.clone()]), bt.clone()),
        (Prim::And, bt.clone(), i1.clone()),
        (Prim::Concat, sa.clone(), i1.clone()),
        (Prim::Pow, i1.clone(), sa.clone()),
        (Prim::Lt, sa.clone(), Value::Unit),
        (Prim::TupleGet, Value::Tuple(vec![]), sa.clone()),
    ] {
        assert_eq!(
            eval_prim_scalar(p, &[valid_sib, err.clone()], atoms),
            Ok(err.clone())
        );
        assert_eq!(
            eval_prim_scalar(p, &[bad_sib, err.clone()], atoms),
            Err(KernelError::TypeMismatch { prim: p })
        );
    }
    // `C2-14`: `PathGet` accepts both `KeyPath` and scalar 1-step keypaths at arg 0,
    // and rejects non-`Int` index operands at arg 1 even when arg 0 is an atom.
    assert_eq!(
        eval_prim_scalar(Prim::PathGet, &[Value::KeyPath(vec![]), err.clone()], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::PathGet, &[sa.clone(), err.clone()], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::PathGet, &[err.clone(), sa.clone()], atoms),
        Err(KernelError::TypeMismatch {
            prim: Prim::PathGet
        })
    );
    assert_eq!(
        eval_prim_scalar(Prim::Pow, &[err.clone(), i1.clone()], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::TupleGet, &[err.clone(), i1.clone()], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_scalar(Prim::PathGet, &[err.clone(), i1.clone()], atoms),
        Ok(err.clone())
    );
    assert!(eval_prim_scalar(Prim::At, &[], atoms).is_err());
    assert!(eval_prim_scalar(Prim::Eq, &[], atoms).is_err());
    assert!(eval_prim_scalar(Prim::Ne, &[], atoms).is_err());
    assert!(eval_prim_scalar(Prim::IsAtom, &[i1.clone(), i2.clone()], atoms).is_err());
    assert!(eval_prim_scalar(Prim::Neg, &[], atoms).is_err());
    assert!(eval_prim_scalar(Prim::Neg, std::slice::from_ref(&bt), atoms).is_err());
    assert!(eval_prim_scalar(Prim::Add, std::slice::from_ref(&i1), atoms).is_err());
    assert!(eval_prim_scalar(Prim::Add, &[i1.clone(), r1.clone()], atoms).is_err());
    assert!(eval_prim_scalar(Prim::And, &[i1.clone(), i2.clone()], atoms).is_err());

    // Reduce edge cases: empty identities, empty CanonicalTreeFold, mixed carriers, compensated errors, atom merge.
    let empty_tree = CanonicalTreeFold::new();
    let mut comb = |a: Value, b: Value| eval_prim_scalar(Prim::Add, &[a, b], atoms);
    assert_eq!(empty_tree.current_prefix(&mut comb), Ok(None));
    assert_eq!(empty_tree.finish(&mut comb), Ok(None));
    assert_eq!(
        fold_values_prim(Prim::Add, vec![], None, FoldPolicy::Default, atoms),
        Ok(Value::Int(Int::zero()))
    );
    assert_eq!(
        fold_values_prim(Prim::Mul, vec![], None, FoldPolicy::Default, atoms),
        Ok(Value::Int(Int::one()))
    );
    assert_eq!(
        fold_values_prim(Prim::BitAnd, vec![], None, FoldPolicy::Default, atoms),
        Ok(Value::Int(Int::from(-1)))
    );
    assert_eq!(
        fold_values_prim(Prim::And, vec![], None, FoldPolicy::Default, atoms),
        Ok(bt.clone())
    );
    assert_eq!(
        fold_values_prim(Prim::Or, vec![], None, FoldPolicy::Default, atoms),
        Ok(bf.clone())
    );
    assert_eq!(
        fold_values_prim(Prim::Concat, vec![], None, FoldPolicy::Default, atoms),
        Ok(Value::Str(String::new()))
    );
    assert_eq!(
        fold_values_prim(Prim::Min, vec![], None, FoldPolicy::Default, atoms),
        Ok(Value::atom(atoms.empty))
    );
    assert_eq!(
        fold_values_prim(
            Prim::Add,
            vec![i1.clone(), r1],
            None,
            FoldPolicy::Default,
            atoms
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );
    assert_eq!(
        fold_values_prim(
            Prim::Add,
            vec![i1.clone(), err.clone(), i2.clone()],
            None,
            FoldPolicy::Default,
            atoms
        ),
        Ok(err)
    );
    assert_eq!(
        fold_values_prim(
            Prim::Add,
            vec![i1, i2],
            None,
            FoldPolicy::Compensated,
            atoms
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );
    assert_eq!(
        fold_values_prim(
            Prim::Mul,
            vec![f1, f2],
            None,
            FoldPolicy::Compensated,
            atoms
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Mul })
    );
}
