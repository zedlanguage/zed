//! Adversarial pre-v0.0.1 soundness tests for `zed-kernel` semantics vs `design/`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, Prim, SurfaceOrdering, Term, TermArena, Value, eval_with_interner, ieee_order,
    surface_max, surface_min, surface_order,
};
use zed_num::{CanonF64, Int};

type TestRes = Result<(), Box<dyn Error>>;

/// Bug K1: `compare_values` drops trailing `NaN` in tuple comparisons, and
/// `surface_extremum` is non-commutative when both tuples contain `NaN`.
#[test]
fn tuple_comparison_and_min_max_propagate_trailing_nan_and_are_commutative() {
    let nan = Value::F64(CanonF64::new(f64::NAN));
    let t_left_nan = Value::Tuple(vec![Value::F64(CanonF64::new(1.0)), nan.clone()]);
    let t_right_ok = Value::Tuple(vec![
        Value::F64(CanonF64::new(2.0)),
        Value::F64(CanonF64::new(0.0)),
    ]);

    assert!(
        matches!(
            ieee_order(&t_left_nan, &t_right_ok),
            Some(SurfaceOrdering::UnorderedNan {
                left_nan: true,
                right_nan: false,
            })
        ),
        "trailing NaN in tuple must produce UnorderedNan, got {:?}",
        ieee_order(&t_left_nan, &t_right_ok)
    );
    assert!(
        matches!(
            surface_order(&t_left_nan, &t_right_ok),
            Some(SurfaceOrdering::UnorderedNan {
                left_nan: true,
                right_nan: false,
            })
        ),
        "surface_order must propagate trailing NaN"
    );
    assert_eq!(
        surface_max(&t_left_nan, &t_right_ok),
        Some(t_left_nan.clone()),
        "max((1.0, NaN), (2.0, 0.0)) must propagate NaN instead of dropping it"
    );

    let t_nan_1 = Value::Tuple(vec![nan.clone(), Value::F64(CanonF64::new(1.0))]);
    let t_nan_2 = Value::Tuple(vec![nan, Value::F64(CanonF64::new(2.0))]);
    assert_eq!(
        surface_min(&t_nan_1, &t_nan_2),
        surface_min(&t_nan_2, &t_nan_1),
        "surface_min on two NaN tuples must be commutative"
    );
    assert_eq!(
        surface_max(&t_nan_1, &t_nan_2),
        surface_max(&t_nan_2, &t_nan_1),
        "surface_max on two NaN tuples must be commutative"
    );
}

/// Bug K2: `scanExclusive` linear path spuriously evaluates `step_fn` on the
/// final element (`elems[n - 1]`), diverging from the canonical-tree path.
#[test]
fn scan_exclusive_linear_does_not_evaluate_step_on_final_element() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut env = BTreeMap::new();
    let mut arena = TermArena::new();
    let p_a = interner.intern("a");
    let p_b = interner.intern("b");
    let va = arena.alloc(Term::Var(p_a));
    let vb = arena.alloc(Term::Var(p_b));
    let div_body = arena.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![va, vb],
    });
    let step_fn = arena.alloc(Term::Lambda {
        params: vec![p_a, p_b],
        body: div_body,
    });
    let coll = arena.alloc(Term::Lit(Value::Tuple(vec![
        Value::Int(Int::from(10)),
        Value::Int(Int::from(0)),
    ])));
    // flags: bit 0 = exclusive (1), bit 1 = has_init (2), bit 2 = linear (0) => 3.
    let flags_linear = arena.alloc(Term::Lit(Value::Int(Int::from(17))));
    let init = arena.alloc(Term::Lit(Value::Int(Int::from(100))));
    let scan_linear = arena.alloc(Term::Prim {
        prim: Prim::PrefixScan,
        args: vec![coll, flags_linear, step_fn, init],
    });
    // Canonical-tree mode: bit 2 = canonical_tree (4) => 7.
    let flags_tree = arena.alloc(Term::Lit(Value::Int(Int::from(21))));
    let scan_tree = arena.alloc(Term::Prim {
        prim: Prim::PrefixScan,
        args: vec![coll, flags_tree, step_fn, init],
    });

    let lin_val = eval_with_interner(&arena, scan_linear, &mut env, atoms, &interner)?;
    let tree_val = eval_with_interner(&arena, scan_tree, &mut env, atoms, &interner)?;
    assert_eq!(
        lin_val, tree_val,
        "linear scanExclusive must match canonical-tree scanExclusive without invoking step on last element"
    );
    Ok(())
}
