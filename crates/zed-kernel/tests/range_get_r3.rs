//! Regression tests for 0-based ordinal `Prim::RangeGet` in `zed-kernel`
//! (matching `zed-rt`'s `zed_rt_range_get` and `Prim::RangeSlice`).

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, IntRange, KernelError, Prim, Term, TermArena, Value, eval};
use zed_num::Int;

fn eval_range_get(
    arena: &mut TermArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let arg_terms = args
        .into_iter()
        .map(|v| arena.alloc(Term::Lit(v)))
        .collect();
    let root = arena.alloc(Term::Prim {
        prim: Prim::RangeGet,
        args: arg_terms,
    });
    let mut env = BTreeMap::new();
    eval(arena, root, &mut env, atoms)
}

#[test]
fn range_get_zero_based_ordinal_semantics_and_edges() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut a = TermArena::new();
    let i = |n: i64| Value::Int(Int::from(n));
    let oob = Value::atom(atoms.out_of_bounds);
    let err = Value::atom(atoms.div_by_zero);

    // Closed range `10..=20` (length 11): indices 0..=10 hit 10..=20; -1 and 11 miss.
    let closed = Value::Range(IntRange::closed(Int::from(10), Int::from(20)));
    assert_eq!(
        eval_range_get(&mut a, vec![closed.clone(), i(0)], atoms),
        Ok(i(10))
    );
    assert_eq!(
        eval_range_get(&mut a, vec![closed.clone(), i(2)], atoms),
        Ok(i(12))
    );
    assert_eq!(
        eval_range_get(&mut a, vec![closed.clone(), i(10)], atoms),
        Ok(i(20))
    );
    assert_eq!(
        eval_range_get(&mut a, vec![closed.clone(), i(11)], atoms),
        Ok(oob.clone())
    );
    assert_eq!(
        eval_range_get(&mut a, vec![closed.clone(), i(-1)], atoms),
        Ok(oob.clone())
    );

    // Half-open range `10..<13` (length 3): indices 0..=2 hit; 3 misses.
    let half = Value::Range(IntRange::half_open(Int::from(10), Int::from(13)));
    assert_eq!(
        eval_range_get(&mut a, vec![half.clone(), i(0)], atoms),
        Ok(i(10))
    );
    assert_eq!(
        eval_range_get(&mut a, vec![half.clone(), i(2)], atoms),
        Ok(i(12))
    );
    assert_eq!(
        eval_range_get(&mut a, vec![half, i(3)], atoms),
        Ok(oob.clone())
    );

    // Empty range `10..=5`: index 0 misses.
    let empty = Value::Range(IntRange::closed(Int::from(10), Int::from(5)));
    assert_eq!(
        eval_range_get(&mut a, vec![empty, i(0)], atoms),
        Ok(oob.clone())
    );

    // Open range `100..`: non-negative ordinal returns `100 + idx`, negative misses.
    let open = Value::Range(IntRange::open(Int::from(100)));
    assert_eq!(
        eval_range_get(&mut a, vec![open.clone(), i(0)], atoms),
        Ok(i(100))
    );
    assert_eq!(
        eval_range_get(&mut a, vec![open.clone(), i(5)], atoms),
        Ok(i(105))
    );
    assert_eq!(eval_range_get(&mut a, vec![open, i(-1)], atoms), Ok(oob));

    // Atom bubbling and type/arity mismatch errors.
    assert_eq!(
        eval_range_get(&mut a, vec![err.clone(), i(0)], atoms),
        Ok(err.clone())
    );
    assert_eq!(
        eval_range_get(&mut a, vec![closed.clone(), err.clone()], atoms),
        Ok(err.clone())
    );
    assert!(matches!(
        eval_range_get(&mut a, vec![Value::Bool(true), i(0)], atoms),
        Err(KernelError::TypeMismatch {
            prim: Prim::RangeGet
        })
    ));
    assert!(matches!(
        eval_range_get(&mut a, vec![closed.clone(), Value::Bool(true)], atoms),
        Err(KernelError::TypeMismatch {
            prim: Prim::RangeGet
        })
    ));
    assert!(matches!(
        eval_range_get(&mut a, vec![err, Value::Bool(true)], atoms),
        Err(KernelError::TypeMismatch {
            prim: Prim::RangeGet
        })
    ));
    assert!(matches!(
        eval_range_get(&mut a, vec![closed], atoms),
        Err(KernelError::TypeMismatch {
            prim: Prim::RangeGet
        })
    ));
}
