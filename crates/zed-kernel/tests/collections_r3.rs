//! R3-01 kernel collection primitive tests: `Array*`, `Map*`, `Set*`,
//! `Bytes*` (including `Value::Bytes` equality & ordering), `RangeSlice`,
//! atom bubbling, and error/type-mismatch coverage.

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, IntRange, KernelError, Prim, SurfaceOrdering, Term, TermArena, Value, eval,
    ieee_order, surface_eq,
};
use zed_num::Int;

type TestRes = Result<(), Box<dyn Error>>;

fn eval_prim_val(
    arena: &mut TermArena,
    prim: Prim,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let arg_terms = args
        .into_iter()
        .map(|v| arena.alloc(Term::Lit(v)))
        .collect();
    let root = arena.alloc(Term::Prim {
        prim,
        args: arg_terms,
    });
    let mut env = BTreeMap::new();
    eval(arena, root, &mut env, atoms)
}

#[test]
fn array_map_set_bytes_and_range_collection_prims() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut a = TermArena::new();
    let i = |n: i64| Value::Int(Int::from(n));
    let arr = Value::Tuple(vec![i(10), i(20), i(30)]);

    // Array ops: len, push, pop, set, slice, concat.
    assert_eq!(
        eval_prim_val(&mut a, Prim::ArrayLen, vec![arr.clone()], atoms),
        Ok(i(3))
    );
    let pushed = eval_prim_val(&mut a, Prim::ArrayPush, vec![arr.clone(), i(40)], atoms)?;
    assert_eq!(pushed, Value::Tuple(vec![i(10), i(20), i(30), i(40)]));
    assert_eq!(
        eval_prim_val(&mut a, Prim::ArrayPop, vec![arr.clone()], atoms),
        Ok(Value::Tuple(vec![Value::Tuple(vec![i(10), i(20)]), i(30)]))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::ArrayPop, vec![Value::Tuple(vec![])], atoms),
        Ok(Value::atom(atoms.empty))
    );
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::ArraySet,
            vec![arr.clone(), i(1), i(99)],
            atoms
        ),
        Ok(Value::Tuple(vec![i(10), i(99), i(30)]))
    );
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::ArraySet,
            vec![arr.clone(), i(9), i(99)],
            atoms
        ),
        Ok(Value::atom(atoms.out_of_bounds))
    );
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::ArraySet,
            vec![arr.clone(), i(-1), i(99)],
            atoms
        ),
        Ok(Value::atom(atoms.out_of_bounds))
    );
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::ArraySlice,
            vec![arr.clone(), i(1), i(3)],
            atoms
        ),
        Ok(Value::Tuple(vec![i(20), i(30)]))
    );
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::ArraySlice,
            vec![arr.clone(), i(-5), i(99)],
            atoms
        ),
        Ok(arr.clone())
    );
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::ArrayConcat,
            vec![Value::Tuple(vec![i(1)]), Value::Tuple(vec![i(2), i(3)])],
            atoms,
        ),
        Ok(Value::Tuple(vec![i(1), i(2), i(3)]))
    );

    // Map ops: empty/non-empty make, get, set, remove, keys, values, ContainsKey, Count.
    assert_eq!(
        eval_prim_val(&mut a, Prim::MapMake, vec![], atoms),
        Ok(Value::Family(BTreeMap::new()))
    );
    let m0 = eval_prim_val(
        &mut a,
        Prim::MapMake,
        vec![i(2), Value::Str("b".into()), i(1), Value::Str("a".into())],
        atoms,
    )?;
    let m1 = eval_prim_val(
        &mut a,
        Prim::MapSet,
        vec![m0.clone(), i(3), Value::Str("c".into())],
        atoms,
    )?;
    let m2 = eval_prim_val(&mut a, Prim::MapRemove, vec![m1, i(2)], atoms)?;
    assert_eq!(
        eval_prim_val(&mut a, Prim::MapKeys, vec![m2.clone()], atoms),
        Ok(Value::Tuple(vec![i(1), i(3)]))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::MapValues, vec![m2.clone()], atoms),
        Ok(Value::Tuple(vec![
            Value::Str("a".into()),
            Value::Str("c".into())
        ]))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::MapGet, vec![m2.clone(), i(1)], atoms),
        Ok(Value::Str("a".into()))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::MapGet, vec![m2.clone(), i(2)], atoms),
        Ok(Value::atom(atoms.not_found))
    );
    // Contiguous-int keys `{1, 2}` MUST still return `#notFound` via `MapGet`!
    assert_eq!(
        eval_prim_val(&mut a, Prim::MapGet, vec![m0, i(9)], atoms),
        Ok(Value::atom(atoms.not_found))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::ContainsKey, vec![i(3), m2.clone()], atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::Count, vec![m2], atoms),
        Ok(i(2))
    );

    // Set ops: empty/non-empty make, insert, remove, union, inter, diff.
    assert_eq!(
        eval_prim_val(&mut a, Prim::SetMake, vec![], atoms),
        Ok(Value::Family(BTreeMap::new()))
    );
    let s1 = eval_prim_val(&mut a, Prim::SetMake, vec![i(1), i(2), i(2)], atoms)?;
    let s2 = eval_prim_val(&mut a, Prim::SetInsert, vec![s1.clone(), i(3)], atoms)?;
    let s3 = eval_prim_val(&mut a, Prim::SetRemove, vec![s2.clone(), i(1)], atoms)?;
    assert_eq!(
        eval_prim_val(&mut a, Prim::Count, vec![s3.clone()], atoms),
        Ok(i(2))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::MapGet, vec![s3.clone(), i(9)], atoms),
        Ok(Value::atom(atoms.not_found))
    );
    let su = eval_prim_val(&mut a, Prim::SetUnion, vec![s1.clone(), s3.clone()], atoms)?;
    assert_eq!(
        eval_prim_val(&mut a, Prim::Count, vec![su], atoms),
        Ok(i(3))
    );
    let si = eval_prim_val(&mut a, Prim::SetInter, vec![s1.clone(), s3.clone()], atoms)?;
    assert_eq!(
        eval_prim_val(&mut a, Prim::Count, vec![si], atoms),
        Ok(i(1))
    );
    let sd = eval_prim_val(&mut a, Prim::SetDiff, vec![s1, s3], atoms)?;
    assert_eq!(
        eval_prim_val(&mut a, Prim::ContainsKey, vec![i(1), sd], atoms),
        Ok(Value::Bool(true))
    );

    // Bytes ops + Value::Bytes equality and unsigned lexicographic ordering.
    assert_eq!(
        eval_prim_val(&mut a, Prim::BytesMake, vec![], atoms),
        Ok(Value::Bytes(vec![]))
    );
    let b1 = eval_prim_val(&mut a, Prim::BytesMake, vec![i(1), i(10), i(255)], atoms)?;
    let b2 = eval_prim_val(&mut a, Prim::BytesMake, vec![i(1), i(20)], atoms)?;
    assert!(surface_eq(&b1, &Value::Bytes(vec![1, 10, 255])));
    assert!(!surface_eq(&b1, &b2));
    assert_eq!(ieee_order(&b1, &b2), Some(SurfaceOrdering::Less));
    assert_eq!(
        eval_prim_val(&mut a, Prim::BytesLen, vec![b1.clone()], atoms),
        Ok(i(3))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::BytesGet, vec![b1.clone(), i(2)], atoms),
        Ok(i(255))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::BytesGet, vec![b1.clone(), i(9)], atoms),
        Ok(Value::atom(atoms.out_of_bounds))
    );
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::BytesSlice,
            vec![b1.clone(), i(1), i(3)],
            atoms
        ),
        Ok(Value::Bytes(vec![10, 255]))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::BytesConcat, vec![b1, b2], atoms),
        Ok(Value::Bytes(vec![1, 10, 255, 1, 20]))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::BytesMake, vec![i(300)], atoms),
        Ok(Value::atom(atoms.invalid))
    );

    // RangeSlice on finite and open ranges.
    let r_fin = Value::Range(IntRange::closed(Int::from(10), Int::from(20)));
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::RangeSlice,
            vec![r_fin.clone(), i(2), i(5)],
            atoms
        ),
        Ok(Value::Range(IntRange::half_open(
            Int::from(12),
            Int::from(15)
        )))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::RangeSlice, vec![r_fin, i(-2), i(100)], atoms),
        Ok(Value::Range(IntRange::half_open(
            Int::from(10),
            Int::from(21)
        )))
    );
    let r_open = Value::Range(IntRange::open(Int::from(5)));
    assert_eq!(
        eval_prim_val(&mut a, Prim::RangeSlice, vec![r_open, i(3), i(7)], atoms),
        Ok(Value::Range(IntRange::half_open(
            Int::from(8),
            Int::from(12)
        )))
    );
    Ok(())
}

#[test]
fn collection_prims_atom_bubbling_and_type_mismatch_edges() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut a = TermArena::new();
    let i = |n: i64| Value::Int(Int::from(n));
    let err = Value::atom(atoms.div_by_zero);
    let arr = Value::Tuple(vec![i(1)]);
    let bs = Value::Bytes(vec![1, 2]);
    let rng = Value::Range(IntRange::closed(Int::zero(), Int::from(5)));
    let fam = Value::Family(BTreeMap::new());
    let open = Value::Range(IntRange::open(Int::zero()));

    // Atom bubbling across every collection prim.
    assert_eq!(
        eval_prim_val(&mut a, Prim::ArrayLen, vec![err.clone()], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::ArrayPush, vec![err.clone(), i(1)], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::ArrayPop, vec![err.clone()], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::ArraySet,
            vec![arr.clone(), err.clone(), i(2)],
            atoms
        ),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::ArraySlice,
            vec![arr.clone(), i(0), err.clone()],
            atoms
        ),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::ArrayConcat, vec![arr, err.clone()], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::MapSet, vec![err.clone(), i(1), i(2)], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::MapRemove, vec![err.clone(), i(1)], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::MapKeys, vec![err.clone()], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::MapValues, vec![err.clone()], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::SetInsert, vec![err.clone(), i(1)], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::SetUnion,
            vec![fam.clone(), err.clone()],
            atoms
        ),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::BytesMake, vec![i(1), err.clone()], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::BytesLen, vec![err.clone()], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::BytesGet, vec![bs.clone(), err.clone()], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::BytesSlice,
            vec![bs.clone(), i(0), err.clone()],
            atoms
        ),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::BytesConcat,
            vec![bs.clone(), err.clone()],
            atoms
        ),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::RangeSlice,
            vec![rng, i(0), err.clone()],
            atoms
        ),
        Ok(err.clone())
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::Lt, vec![bs, err.clone()], atoms),
        Ok(err.clone())
    );

    // Unbounded family rejection on MapKeys/MapValues/SetUnion.
    assert!(matches!(
        eval_prim_val(&mut a, Prim::MapKeys, vec![open.clone()], atoms),
        Err(KernelError::UnboundedFamily("keys"))
    ));
    assert!(matches!(
        eval_prim_val(&mut a, Prim::MapValues, vec![open], atoms),
        Err(KernelError::UnboundedFamily("values"))
    ));

    // TypeMismatch checks on wrong arity and wrong carrier.
    for (prim, bad_args) in [
        (Prim::MapMake, vec![i(1)]),
        (Prim::ArrayLen, vec![Value::Bool(true)]),
        (Prim::ArrayPush, vec![Value::Bool(true), i(1)]),
        (Prim::ArrayPop, vec![Value::Bool(true)]),
        (Prim::ArraySet, vec![Value::Bool(true), i(0), i(1)]),
        (Prim::ArraySlice, vec![Value::Bool(true), i(0), i(1)]),
        (
            Prim::ArrayConcat,
            vec![Value::Bool(true), Value::Bool(false)],
        ),
        (Prim::BytesMake, vec![Value::Bool(true)]),
        (Prim::BytesLen, vec![Value::Bool(true)]),
        (Prim::BytesGet, vec![Value::Bool(true), i(0)]),
        (Prim::BytesSlice, vec![Value::Bool(true), i(0), i(1)]),
        (
            Prim::BytesConcat,
            vec![Value::Bool(true), Value::Bool(false)],
        ),
        (Prim::RangeSlice, vec![Value::Bool(true), i(0), i(1)]),
        (Prim::MapSet, vec![Value::Bool(true), i(0), i(1)]),
        (Prim::MapSet, vec![fam.clone()]),
        (Prim::ArrayPush, vec![Value::Tuple(vec![i(1)])]),
        (Prim::SetUnion, vec![Value::Bool(true), fam.clone()]),
        (Prim::SetUnion, vec![fam.clone(), Value::Bool(true)]),
        (Prim::MapGet, vec![Value::Bool(true), i(0)]),
        (Prim::MapRemove, vec![Value::Bool(true), i(0)]),
        (Prim::SetInsert, vec![Value::Bool(true), i(0)]),
        (Prim::SetUnion, vec![err.clone(), Value::Bool(true)]),
    ] {
        assert!(matches!(
            eval_prim_val(&mut a, prim, bad_args, atoms),
            Err(KernelError::TypeMismatch { .. })
        ));
    }

    // MapGet atom bubbling + Lazy family materialization + SetInter/Diff rk<k + RangeSlice lo>len.
    assert_eq!(
        eval_prim_val(&mut a, Prim::MapGet, vec![err.clone(), i(1)], atoms),
        Ok(err.clone())
    );
    let r_small = Value::Range(IntRange::closed(Int::from(0), Int::from(2)));
    assert_eq!(
        eval_prim_val(&mut a, Prim::MapGet, vec![r_small.clone(), i(1)], atoms),
        Ok(i(1))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::RangeSlice, vec![r_small, i(10), i(20)], atoms),
        Ok(Value::Range(IntRange::half_open(
            Int::from(3),
            Int::from(3)
        )))
    );
    let s_hi = eval_prim_val(&mut a, Prim::SetMake, vec![i(2), i(4)], atoms)
        .unwrap_or_else(|_| fam.clone());
    let s_lo = eval_prim_val(&mut a, Prim::SetMake, vec![i(1), i(2), i(3)], atoms).unwrap_or(fam);
    assert_eq!(
        eval_prim_val(
            &mut a,
            Prim::SetInter,
            vec![s_hi.clone(), s_lo.clone()],
            atoms
        )
        .and_then(|s| eval_prim_val(&mut a, Prim::Count, vec![s], atoms)),
        Ok(i(1))
    );
    assert_eq!(
        eval_prim_val(&mut a, Prim::SetDiff, vec![s_hi, s_lo], atoms).and_then(|s| eval_prim_val(
            &mut a,
            Prim::Count,
            vec![s],
            atoms
        )),
        Ok(i(1))
    );
    // Definedness Fix with domain and atom init bubbles atom cleanly.
    let self_v = interner.intern("f");
    let key_v = interner.intern("k");
    let init_t = a.alloc(Term::Lit(err.clone()));
    let dom_t = a.alloc(Term::Lit(Value::Range(IntRange::closed(
        Int::zero(),
        Int::one(),
    ))));
    let step_t = a.alloc(Term::Lit(i(0)));
    let fix_t = a.alloc(Term::Fix {
        self_var: self_v,
        init: init_t,
        step: step_t,
        kind: zed_kernel::FixKind::Definedness {
            key_var: key_v,
            domain: Some(dom_t),
        },
    });
    let mut env = BTreeMap::new();
    assert_eq!(eval(&a, fix_t, &mut env, atoms), Ok(err));
}
