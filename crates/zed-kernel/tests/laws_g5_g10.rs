//! G5-G10 algebraic law verification and finite-model tests (including
//! negative controls) against the reference kernel evaluator.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};

use zed_kernel::{
    BuiltinAtoms, CanonicalTreeFold, CompensatedSum, DiscardMode, FoldPolicy, KernelError, Prim,
    ReindexWitness, Term, TermArena, TermId, Value, eval, eval_prim_scalar, fold_values_prim,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

fn int_family(pairs: &[(i64, i64)]) -> Value {
    let mut map = BTreeMap::new();
    for &(k, v) in pairs {
        map.insert(Value::Int(Int::from(k)), Value::Int(Int::from(v)));
    }
    Value::Family(map)
}

fn unwrap_family(val: Value) -> BTreeMap<Value, Value> {
    match val.into_family() {
        Ok(m) => m,
        Err(other) => {
            assert!(
                matches!(other, Value::Family(_)),
                "expected family, got {other:?}"
            );
            BTreeMap::new()
        }
    }
}

#[test]
fn g5_g6_g7_linearity_joins_and_bijective_affine_inverse() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let mut arena = TermArena::new();

    // G5: group(f)(a ⊎ b) == group(f)(a) ⊎ group(f)(b) with shared outer group keys.
    let fa = arena.alloc(Term::Lit(int_family(&[(0, 2), (1, 3)])));
    let fb = arena.alloc(Term::Lit(int_family(&[(2, 4), (3, 5)])));
    let v_var = arena.alloc(Term::Var(v));
    let two = int_lit(&mut arena, 2);
    let mod2 = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![v_var, two],
    });
    let mod2_fn = arena.alloc(Term::Lambda {
        params: vec![v],
        body: mod2,
    });

    let union_ab = arena.alloc(Term::Prim {
        prim: Prim::Union,
        args: vec![fa, fb],
    });
    let lhs = arena.alloc(Term::Prim {
        prim: Prim::Group,
        args: vec![union_ab, mod2_fn],
    });
    let ga = arena.alloc(Term::Prim {
        prim: Prim::Group,
        args: vec![fa, mod2_fn],
    });
    let gb = arena.alloc(Term::Prim {
        prim: Prim::Group,
        args: vec![fb, mod2_fn],
    });
    let rhs = arena.alloc(Term::Prim {
        prim: Prim::Union,
        args: vec![ga, gb],
    });
    let mut env = BTreeMap::new();
    let expected_g5 = Value::Family(BTreeMap::from([
        (Value::Int(Int::from(0)), int_family(&[(0, 2), (2, 4)])),
        (Value::Int(Int::from(1)), int_family(&[(1, 3), (3, 5)])),
    ]));
    let lhs_val = eval(&arena, lhs, &mut env, atoms).expect("G5 lhs must succeed");
    let rhs_val = eval(&arena, rhs, &mut env, atoms).expect("G5 rhs must succeed");
    assert_eq!(lhs_val, expected_g5);
    assert_eq!(rhs_val, expected_g5);

    // Negative control: overlapping keys in `Union` raise `KeyCollision`.
    let dup = arena.alloc(Term::Prim {
        prim: Prim::Union,
        args: vec![fa, fa],
    });
    assert!(matches!(
        eval(&arena, dup, &mut env, atoms),
        Err(KernelError::KeyCollision { .. })
    ));

    // G6: Inner join via `Discard` membership + `Fam` pairing.
    let left = arena.alloc(Term::Lit(int_family(&[(1, 10), (2, 20), (3, 30)])));
    let right = arena.alloc(Term::Lit(int_family(&[(2, 200), (3, 300), (4, 400)])));
    let k_var = arena.alloc(Term::Var(k));
    let in_right = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![k_var, right],
    });
    let shared_dom = arena.alloc(Term::Discard {
        source: left,
        key_var: k,
        val_var: v,
        pred: in_right,
        mode: DiscardMode::Shallow,
    });
    let lv = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![left, k_var],
    });
    let rv = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![right, k_var],
    });
    let pair = arena.alloc(Term::Tuple(vec![lv, rv]));
    let joined = arena.alloc(Term::Fam {
        domain: shared_dom,
        key_var: k,
        body: pair,
    });
    let jmap = unwrap_family(eval(&arena, joined, &mut env, atoms).unwrap());
    assert_eq!(jmap.len(), 2);
    assert_eq!(
        jmap.get(&Value::Int(Int::from(2))),
        Some(&Value::Tuple(vec![
            Value::Int(Int::from(20)),
            Value::Int(Int::from(200))
        ]))
    );

    // G7: Bijective affine packing with Euclidean div/mod including negative coordinates.
    let mut grid = BTreeMap::new();
    for r in -3..=2 {
        for c in 0..4 {
            grid.insert(
                Value::Tuple(vec![Value::Int(Int::from(r)), Value::Int(Int::from(c))]),
                Value::Int(Int::from(r * 10 + c)),
            );
        }
    }
    let grid_t = arena.alloc(Term::Lit(Value::Family(grid.clone())));
    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let four = int_lit(&mut arena, 4);
    let t0 = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![k_var, zero],
    });
    let t1 = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![k_var, one],
    });
    let r4 = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![t0, four],
    });
    let pack = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![r4, t1],
    });
    let packed = arena.alloc(Term::Reindex {
        source: grid_t,
        key_var: k,
        val_var: None,
        new_key: pack,
        new_val: None,
        witness: ReindexWitness::Catalog(interner.intern("affinePack")),
    });
    let unpack_r = arena.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![k_var, four],
    });
    let unpack_c = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![k_var, four],
    });
    let unpack = arena.alloc(Term::Tuple(vec![unpack_r, unpack_c]));
    let unpacked = arena.alloc(Term::Reindex {
        source: packed,
        key_var: k,
        val_var: None,
        new_key: unpack,
        new_val: None,
        witness: ReindexWitness::Catalog(interner.intern("affineUnpack")),
    });
    assert_eq!(
        eval(&arena, unpacked, &mut env, atoms),
        Ok(Value::Family(grid))
    );
}

#[test]
fn g8_g9_g10_boom_canonical_tree_scan_and_ordered_values() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);

    // G8: CanonicalTree on 6 elements equals `((e0 + e1) + (e2 + e3)) + (e4 + e5)` bit-for-bit.
    let xs = [1e16_f64, 1.0, -1e16, 1.0, 2.0, 3.0];
    let vals: Vec<Value> = xs.iter().map(|&x| Value::F64(CanonF64::new(x))).collect();
    let tree_res =
        fold_values_prim(Prim::Add, vals.clone(), None, FoldPolicy::Default, atoms).unwrap();
    let expected_tree = ((xs[0] + xs[1]) + (xs[2] + xs[3])) + (xs[4] + xs[5]);
    let left_fold = xs.iter().copied().fold(0.0, |a, b| a + b);
    assert_eq!(tree_res, Value::F64(CanonF64::new(expected_tree)));
    assert_ne!(expected_tree.to_bits(), left_fold.to_bits());

    // Neumaier CompensatedSum recovers exact sum `7.0` matching exact Rat.
    let comp_res = fold_values_prim(
        Prim::Add,
        vals.clone(),
        None,
        FoldPolicy::Compensated,
        atoms,
    )
    .unwrap();
    let exact_rat: Rat = xs
        .iter()
        .fold(Rat::zero(), |acc, &x| acc.add(&Rat::from_f64(x).unwrap()));
    assert_eq!(comp_res, Value::F64(CanonF64::new(7.0)));
    assert_eq!(exact_rat, Rat::from_int(Int::from(7)));
    let mut comp_direct = CompensatedSum::new();
    for &x in &xs {
        comp_direct.push(x);
    }
    assert_eq!(comp_direct.finish(), Some(CanonF64::new(7.0)));

    // Associative prim fold agrees between CanonicalTree and Default, while
    // non-associative built-in prims (`Sub`, `Div`, `Mod`, `FDiv`) are rejected (`S2-32`).
    let ints: Vec<Value> = [1, 2, 3, 4]
        .iter()
        .map(|&n| Value::Int(Int::from(n)))
        .collect();
    let add_tree = fold_values_prim(
        Prim::Add,
        ints.clone(),
        None,
        FoldPolicy::CanonicalTree,
        atoms,
    )
    .unwrap();
    let add_left =
        fold_values_prim(Prim::Add, ints.clone(), None, FoldPolicy::Default, atoms).unwrap();
    assert_eq!(add_tree, Value::Int(Int::from(10)));
    assert_eq!(add_left, Value::Int(Int::from(10)));
    for bad in [Prim::Sub, Prim::Div, Prim::Mod, Prim::FDiv] {
        assert_eq!(
            fold_values_prim(bad, ints.clone(), None, FoldPolicy::Default, atoms),
            Err(zed_kernel::KernelError::TypeMismatch { prim: bad })
        );
        assert_eq!(
            fold_values_prim(bad, ints.clone(), None, FoldPolicy::CanonicalTree, atoms),
            Err(zed_kernel::KernelError::TypeMismatch { prim: bad })
        );
    }

    // G9: Canonical-tree prefix scan matches CanonicalTreeFold on every prefix 0..=i bit-for-bit.
    let mut tree = CanonicalTreeFold::new();
    let mut combine = |a: Value, b: Value| eval_prim_scalar(Prim::Add, &[a, b], atoms);
    for (i, v) in vals.iter().enumerate() {
        tree.push(v.clone(), &mut combine).unwrap();
        let scan_i = tree.current_prefix(&mut combine).unwrap().unwrap();
        let direct_i = fold_values_prim(
            Prim::Add,
            vals[..=i].to_vec(),
            None,
            FoldPolicy::CanonicalTree,
            atoms,
        )
        .unwrap();
        assert_eq!(scan_i, direct_i);
    }

    // G10: OrderedValues densifies arbitrary keys onto 0..<n in key order.
    let mut arena = TermArena::new();
    let sparse = arena.alloc(Term::Lit(int_family(&[(10, 100), (20, 200), (50, 500)])));
    let dense = arena.alloc(Term::Prim {
        prim: Prim::OrderedValues,
        args: vec![sparse],
    });
    let mut env = BTreeMap::new();
    assert_eq!(
        eval(&arena, dense, &mut env, atoms),
        Ok(int_family(&[(0, 100), (1, 200), (2, 500)]))
    );
}
